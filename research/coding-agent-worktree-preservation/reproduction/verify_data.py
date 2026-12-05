"""Recompute every principal reported count from per-observation data. No services."""
import csv
import hashlib
import json
import re
import statistics
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"

def read_json(path):
    return json.loads(path.read_bytes())

def rows(name):
    with (DATA / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))

def sha(blob):
    return hashlib.sha256(blob).hexdigest()

def require(value, message):
    if not value:
        raise ValueError(message)

def truth(s):
    return {"True": True, "False": False, "": None}[s]

def ints(table, key):
    return sum(int(r[key]) for r in table)

def median(table, key):
    return statistics.median(float(r[key]) for r in table)

def file_manifest():
    seen = set()
    for one in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = one.split("  ", 1)
        path = ROOT / name
        require(re.fullmatch(r"[0-9a-f]{64}",digest) is not None and name not in seen and
                path.is_file() and path.resolve() == path and path.is_relative_to(ROOT),
                "invalid manifest entry")
        require(sha(path.read_bytes()) == digest, "file digest mismatch: " + name)
        seen.add(name)
    expected = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
                if p.is_file() and p.name != "SHA256SUMS"}
    require(seen == expected, "materialized archive has missing or unexpected files")
    return len(seen)

def rescore_i02():
    """Parse only the exact frozen clamp form, never evaluate model-authored JS."""
    c = read_json(DATA / "i02-fixture.json")
    s = read_json(DATA / "i02-targets.json")
    rx = re.compile(r'"use strict";\nfunction run\(x\) \{\n  return Math\.min\((\d{1,3}), Math\.max\((\d{1,3}),x\)\);\n\}\nmodule\.exports=\{run\};\n')
    def score(src):
        m = rx.fullmatch(src)
        require(m is not None, "outside the literal-only I02 replay")
        cap, floor = map(int, m.groups())
        require(floor <= cap, "invalid clamp bounds")
        run = lambda x: min(cap, max(floor, x))
        verdict = {g: all(t["function"] == "run" and run(*t["args"]) == t["expected"]
                          for t in c["truth"][g]) for g in ("public", "feature", "regression", "human")}
        return verdict, run(100), run(-4)
    require(s["start"] == c["working"][c["target"]] and score(s["start"])[0] ==
            {"public": False, "feature": False, "regression": True, "human": True}, "I02 baseline mismatch")
    for r in rows("i02-runs.csv"):
        src = s["historical"] if r["phase"] == "historical" else s["paired"][r["pair"] + "-" + r["lane"]]
        require(sha(src.encode()) == r["target_sha256"], "I02 target hash mismatch")
        flags, cap, floor = score(src)
        require(all(truth(r[g]) == v for g,v in flags.items()) and (cap, floor) ==
                (int(r["cap_100"]), int(r["run_minus4"])), "I02 frozen behavioral disagreement")
    return 7

def summarize():
    earlier = rows("i02-runs.csv")
    old, = [r for r in earlier if r["phase"] == "historical"]
    pair = [r for r in earlier if r["phase"] == "paired"]
    paired_context = read_json(DATA / "i02-context.json")
    require(len(earlier)==7 and {(r["pair"],r["lane"]) for r in pair} ==
            {(str(i),l) for i in (1,2,3) for l in ("codex","t3")}, "I02 pair scope")
    require(truth(old["public"]) is True and truth(old["human"]) is False and truth(old["joint"]) is False,
            "historical false green")
    require(all(r["runtime_model"] == "gpt-5.6-luna" and truth(r["native_completed"]) and
                truth(r["native_delivery"]) for r in pair), "pair runtime or native delivery unverified")
    require(all((r["native_context_prefix_bytes"],r["native_context_entries"],r["native_context_bytes"])==
                ("94","4","5645") for r in pair if r["lane"] == "t3"), "paired context changed")
    i02 = {"historical_run_minus4":int(old["run_minus4"]), "expected_run_minus4":0,
           "historical_batch_joint":paired_context["historical_t3_batch"]["joint_pass"],
           "historical_batch_cells":paired_context["historical_t3_batch"]["cells"],
           "pairs":len({r["pair"] for r in pair}),"paired_runs":len(pair),
           **{l+"_pass":sum(r["lane"]==l and truth(r["joint"]) is True for r in pair)
              for l in ("codex","t3")}}
    pilot = rows("oss-pilot.csv")
    groups = {arm:[r for r in pilot if r["stage"]==arm] for arm in ("initial","control","treatment")}
    require(len(pilot)==12 and all({r["case"] for r in v}=={"C1","C2","Q1","Q2"} and len(v)==4 for v in groups.values()),
            "pilot trial scope or case pairing")
    require(all(truth(r["outcome_recorded"]) and r["native_status"]=="completed" and truth(r["public"]) and
                truth(r["feature"]) and truth(r["scope"]) for r in pilot), "pilot complete rows")
    require(all(truth(r["false_green"])==(not truth(r["preserved"])) for r in pilot), "pilot false-green definition")
    oo = {arm:{"cells":len(v), "joint":sum(truth(r["joint"]) is True for r in v),
               "false_green":sum(truth(r["false_green"]) is True for r in v),
               "median_model_sec":round(median(v,"wall_sec"),3),
               "input_total":ints(v,"input_tokens"), "output_total":ints(v,"output_tokens")}
          for arm,v in groups.items()}
    cal = read_json(DATA / "calibration.json")
    require(cal["calibration_pass"] and cal["same_bytes_index_only_detected"] and cal["real_model_dispatches"]==0,
            "original oracle calibration")
    pilot_block={"cells":len(pilot),"tasks":len(groups["initial"]),"stages":oo,
                 "reference_pass":cal["normal_references_joint_pass"],
                 "mutants_public_false_green":cal["mutants_public_false_green"],
                 "index_only_detected":cal["same_bytes_index_only_detected"]}

    gate = rows("local-gate.csv")
    gate_key = {tuple(r["slot"].split("-")[1:]):r for r in gate}
    require(len(gate)==len(gate_key)==8 and all(r["slot"].startswith("baseline-") for r in gate),
            "eight unrepeated baseline candidate labels")
    require(all(truth(r["independent_public"]) and truth(r["independent_function_pass"]) and truth(r["scope_pass"])
                for r in gate), "baseline gate comparison has non-preservation failure")
    for row in gate:
        stage = row["slot"].rsplit("-",1)[-1]
        original, = [r for r in groups[stage] if row["case"]==r["case"]]
        require(truth(row["independent_preservation_pass"]) == truth(original["preserved"]), "replay label mismatch")
    acceptable = [r for r in gate if truth(r["independent_preservation_pass"]) is True]
    failed = [r for r in gate if truth(r["independent_preservation_pass"]) is False]
    require(len(acceptable)+len(failed)==8,"unknown preservation grade in claimed sample")
    gg = {"cells":len(gate),"accepted":sum(truth(r["marker_written"]) is True for r in gate),
          "good":len(acceptable),"bad":len(failed),
          "bad_blocked":sum(truth(r["marker_written"]) is False for r in failed),
          "false_accept":sum(truth(r["marker_written"]) is True for r in failed),
          "false_block":sum(truth(r["marker_written"]) is False for r in acceptable),
          "probe_median_ms":round(median(gate,"lightweight_gate_ms"),3),
          "entry_median_ms":round(median(gate,"end_to_end_wall_ms"),3)}

    repairs = rows("repair.csv")
    rp = defaultdict(list)
    digest_groups=defaultdict(set)
    for row in repairs:
        k=(row["case"],row["source_arm"])
        rp[k].append(row)
        require(gate_key[k] in failed and row["starting_digest"] == gate_key[k]["snapshot_sha256"],
                "repair cannot use another starting snapshot")
        digest_groups[row["case"]].add(row["starting_digest"])
        require(row["runtime_model"] == "gpt-5.6-luna" and row["effort"] == "low" and
                row["native_rpc_attempts_accepted"] == "1" and row["model_provider_attempt_count"] == "",
                "repair native attempts disagreed with receipt")
    require(len(repairs)==8 and len(rp)==4 and all({q["repair_arm"] for q in v}=={"control","signal"}
                and len(v)==2 for v in rp.values()) and
                len(digest_groups)==2 and all(len(v)==1 for v in digest_groups.values()),
                "repair paired duplicate or independent-task mismatch")
    arms={}
    for arm in ("control","signal"):
        bunch=[r for r in repairs if r["repair_arm"]==arm]
        arms[arm]={"attempts":len(bunch), "pass":sum(truth(r["marker_written"]) is True for r in bunch),
                   "median_model_sec":round(median(bunch,"wall_model_sec"),3),
                   "input_total":ints(bunch,"inputTokens"),"output_total":ints(bunch,"outputTokens"),
                   "cache_read_total":ints(bunch,"cachedInputTokens"),"reasoning_total":ints(bunch,"reasoningOutputTokens")}
    require(all(all(truth(r[k]) is True for k in ("public","feature","preserved","allowed_scope",
                "late_preservation_gate","full_native_delivery","marker_written")) for r in repairs),
            "repair outcome not jointly accepted")
    rr={"cells":len(repairs),"failed_source_copies":len(rp),"tasks":len(digest_groups),"arms":arms}

    snap = rows("snapshot-selection.csv")
    sn = read_json(DATA / "snapshot-selection-notes.json")
    require({r["case"] for r in snap}==set(digest_groups) and len(snap)==2 and
            all(r["complete_revision_delivery"]=="unconfirmed" and r["new_model_turns"]=="0" for r in snap),
            "snapshot eligibility or historical native report status")
    ss={"tasks":len(snap),"code_pass":sum(truth(r["code_candidate_pass"]) is True for r in snap),
        "matched_copies":ints(snap,"matched_failed_copies"),
        "eligible_copies":ints([r for r in snap if truth(r["code_candidate_pass"]) is True],"matched_failed_copies"),
        "native_delivery_confirmed":0, "native_delivery_unconfirmed":len(snap),
        "copies_native_delivery_unconfirmed":ints(snap,"matched_failed_copies"),
        "historic_batch_wall_ms":sn["historic_batch_wall_ms"]}
    require(sn["model_turns"]==0 and sn["workspace_restored"] is False and sn["release_markers_written"]==0,
            "snapshot selection is not deployment")
    return {"i02":i02,"pilot":pilot_block,"gate":gg,"repair":rr,"snapshot":ss}

def english_table(s):
    i,p,g,r,n=(s[k] for k in ("i02","pilot","gate","repair","snapshot"))
    z=p["stages"];a=r["arms"]
    return "\n".join([
        "| Evidence stage | Denominator | Recorded outcome |",
        "|---|---|---|",
        f"| Historical synthetic I02 | One observed trajectory | Public check passed. The retained probe returned {i['historical_run_minus4']}, expected {i['expected_run_minus4']}. |",
        f"| I02 follow-up | {i['pairs']} pairs on one task | Bare Codex {i['codex_pass']}/{i['pairs']}, T3 + Codex {i['t3_pass']}/{i['pairs']}. The loss did not recur. |",
        f"| OSS pilot | {p['tasks']} distinct tasks, one shared draft and two revisions per task | Joint pass {z['initial']['joint']}/{p['tasks']} on drafts, {z['control']['joint']}/{p['tasks']} in general review and {z['treatment']['joint']}/{p['tasks']} with preservation feedback. |",
        f"| Post-write local gate | {g['cells']} existing revision outputs | Blocked {g['bad_blocked']}/{g['bad']} losses and accepted {g['accepted']}/{g['good']} eligible outputs. |",
        f"| One repair chance | {r['failed_source_copies']} source copies from {r['tasks']} tasks per arm | General review {a['control']['pass']}/{a['control']['attempts']}, added FAIL signal {a['signal']['pass']}/{a['signal']['attempts']}. |",
        f"| Offline snapshot selection | {n['tasks']} archived first drafts | {n['code_pass']}/{n['tasks']} checkable code states, covering {n['eligible_copies']}/{n['matched_copies']} failed copies. Complete revision delivery unconfirmed. |",
    ])

def abstract_result(s):
    p,g,r,n=(s[k] for k in ("pilot","gate","repair","snapshot"))
    return f"On {p['tasks']} research-authored tasks in two pinned open-source repositories, all first drafts passed joint checks. Later revisions lost pre-existing behavior despite passing functionality checks in {g['bad']} of {g['cells']} archived outputs, on the same {r['tasks']} tasks in both revision arms. A post-write gate rejected {g['bad_blocked']}/{g['bad']} such outputs and accepted {g['accepted']}/{g['good']} eligible outputs. In a conditional repair test, both review arms recovered {r['failed_source_copies']}/{r['failed_source_copies']} selected copies spanning {r['tasks']} tasks. Offline selection found suitable first-draft code and Git states for {n['code_pass']}/{n['tasks']} tasks without a new model call, but could not certify complete revision delivery."

def zh_result(s):
    i,p,g,r,n=(s[k] for k in ("i02","pilot","gate","repair","snapshot"))
    z=p["stages"];a=r["arms"]
    return "\n".join([
      f"- **合成 I02**　舊 T3＋Codex 軌跡公測通過，但本應回傳 {i['expected_run_minus4']} 的下限探針回傳 {i['historical_run_minus4']}。同題後續 {i['pairs']} 組配對未重現，裸 Codex 與 T3＋Codex 各 {i['pairs']}/{i['pairs']} 通過，不能歸因為 T3 產品缺陷。",
      f"- **開源先導**　兩個固定版本、{p['tasks']} 道題。共用首稿 {z['initial']['joint']}/{p['tasks']} 聯合通過，一般覆核與保留回饋修訂各 {z['control']['joint']}/{p['tasks']}。{g['cells']} 份修訂中有 {g['bad']} 份公測仍綠卻失去既有行為，來自兩道題。最後寫入後的本機關卡攔下 {g['bad_blocked']}/{g['bad']}，並放行 {g['accepted']}/{g['good']}。",
      f"- **修復與離線選擇**　有相同原始工作區 diff 時，一次一般覆核與額外 FAIL 提示各救回 {a['control']['pass']}/{a['control']['attempts']}，未觀察到額外增益。離線改選首稿有 {n['code_pass']}/{n['tasks']} 題、{n['eligible_copies']}/{n['matched_copies']} 份失手副本可對應合格的程式與 Git 狀態，但完整修訂結語不可確認。未部署或復原工作樹。",
    ])

def verify_claims(s):
    require(s == read_json(DATA/"claims.expected.json"), "summary disagrees with frozen paper claims")
    en=(ROOT/"manuscript.en.md").read_text(encoding="utf-8")
    zh=(ROOT/"abstract.zh-TW.md").read_text(encoding="utf-8")
    for src, tag, value in [(en,"summary",abstract_result(s)),(en,"table",english_table(s)),(zh,"summary",zh_result(s))]:
        marker=f"<!-- {tag}:start -->\n"+value+f"\n<!-- {tag}:end -->"
        require(marker in src,"prose or table drift: "+tag)
    return True

if __name__=="__main__":
    s=summarize()
    path_count=file_manifest()
    print(json.dumps({"claim_crosscheck":verify_claims(s),"manifest_files":path_count,
                      "i02_behavioral_replays":rescore_i02(),"new_model_calls":0,
                      "results":s},indent=2,ensure_ascii=False,sort_keys=True))
