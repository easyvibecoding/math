#!/usr/bin/env python3
"""Recompute descriptive results from published score labels, without a model or network."""
import argparse
import csv
import hashlib
import json
import random
import re
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
FIELDS = "round phase item level model arm repeat outcome bounds math search fetch compute rejected".split()
MODELS = ("Luna", "Terra", "Sol")
VALID = {"correct", "wrong_value", "invalid_format", "missing_answer"}
EXCLUDED = {"unconfirmed", "parameter_rejected"}
TOOL_FIELDS = ("search", "fetch", "compute", "rejected")


def require(condition, why):
    if not condition:
        raise ValueError(why)


def read_rows(path):
    rows, seen = [], set()
    with path.open(encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        require(reader.fieldnames == FIELDS, "Evidence header mismatch")
        for row in reader:
            r, p, item, level, model, arm, rep, outcome = (row[k] for k in FIELDS[:8])
            allowed = {
                "v1": {"pilot": "BC", "core": "BC", "anchor": "A", "verifier": "BC", "calibration": "A"},
                "v2": {"main": "ABC"}, "v3": {"main": "ABC"},
                "v4": {"first": "A", "retry": "BC"},
                "probe": {"probe": ("N", "C", "W", "F", "H", "D", "DC")},
            }
            require(arm in set(allowed.get(r, {}).get(p, ())), "Unrecognized design cell")
            require(model in (MODELS if r == "v1" else MODELS[:2]), "Unrecognized model")
            require(re.fullmatch(r"[IK][0-9]{2}", item) and (item.startswith("K") == (p == "calibration")), "Noncanonical item")
            require(level in ("easy", "medium", "hard", "unstratified") and rep in ("1", "2", "3"), "Invalid tier or repeat")
            require(outcome in (VALID | EXCLUDED if r == "probe" else VALID), "Invalid outcome")
            key = (r, "main" if p in ("pilot", "core") else p, item, model, arm, rep)
            require(key not in seen, "Duplicated experimental record")
            seen.add(key)
            for k in TOOL_FIELDS:
                require(re.fullmatch(r"0|[1-9][0-9]?", row[k]), "Nonnumeric tool count")
                row[k] = int(row[k])
            allowed_tools = set()
            if r == "v1" and p == "verifier":
                allowed_tools.add("compute")
            if r == "probe":
                if arm in {"W", "F", "H"}: allowed_tools.update(("search", "fetch"))
                if arm in {"C", "F", "H", "DC"}: allowed_tools.update(("compute", "rejected"))
                require(bool(row["rejected"]) == (outcome == "parameter_rejected"), "Rejected attempt classification mismatch")
                require(row["fetch"] <= row["search"] and sum(row[k] for k in TOOL_FIELDS) <= 6, "Search or tool budget mismatch")
            require(not any(row[k] for k in TOOL_FIELDS if k not in allowed_tools), "Tool recorded outside its arm")
            require(not any(row[k] for k in TOOL_FIELDS) or outcome != "unconfirmed", "Unconfirmed row cannot support a tool claim")
            for k in ("bounds", "math"):
                expected = ("0", "1") if r == "probe" and outcome in VALID else ("",)
                require(row[k] in expected, "Invalid or unsupported probe score")
            rows.append(row)
    return rows


def correct(r):
    return r["outcome"] == "correct"


def cell(rows):
    n = sum(r["outcome"] in VALID for r in rows)
    result = {"attempts": len(rows), "scorable": n, "correct": sum(map(correct, rows)),
              "outcomes": dict(Counter(r["outcome"] for r in rows)),
              "observed_tool_counts": {k: sum(r[k] for r in rows) for k in TOOL_FIELDS}}
    if rows and rows[0]["round"] == "probe":
        result["math_correct"] = sum(r["math"] == "1" for r in rows)
        result["all_bounds_correct"] = sum(r["bounds"] == "1" for r in rows)
        result["scorable_sessions_with_search"] = sum(r["search"] > 0 and r["outcome"] in VALID for r in rows)
    return result


def paired(right, left):
    return Counter("both_correct" if a and b else "left_only" if a else "right_only" if b else "neither"
                   for a, b in zip(map(correct, left), map(correct, right)))


def by_unit(deltas, seed, scale_inside=False):
    n = len(deltas)
    vals = [float(x) * (100 if scale_inside else 1) for x in deltas]
    rng = random.Random(seed)
    sims = sorted(sum(rng.choices(vals, k=n)) / n for _ in range(10000))
    factor = 1 if scale_inside else 100
    return {"items": n, "better": sum(v > 0 for v in vals), "tied": sum(v == 0 for v in vals),
            "worse": sum(v < 0 for v in vals), "delta_pp": round(factor * sum(vals) / n, 2),
            "exploratory_95_pp": [round(factor * sims[i], 2) for i in (249, 9749)]}


def summarize(rows, provenance):
    def take(r, m=None, a=None, phases=None):
        return [x for x in rows if x["round"] == r and (m is None or x["model"] == m)
                and (a is None or x["arm"] == a) and (phases is None or x["phase"] in phases)]

    def index(block):
        return {(x["item"], x["repeat"]): x for x in block}

    def compare(right, left):
        a, b = index(right), index(left)
        k = sorted(a.keys() & b.keys())
        t = paired([a[i] for i in k], [b[i] for i in k])
        return {"pairs": len(k), **{key: t[key] for key in ("both_correct", "left_only", "right_only", "neither")},
                "delta_pp": round((t["left_only"] - t["right_only"]) * 100 / len(k), 2)}

    require(Counter(x["round"] for x in rows) == {"v1": 504, "v2": 216, "v3": 216, "v4": 134, "probe": 42}, "Wrong round totals")
    phases = Counter(x["phase"] for x in take("v1"))
    require(phases == {"pilot": 54, "core": 270, "anchor": 54, "verifier": 108, "calibration": 18}, "Wrong v1 phase totals")
    totals = {"v1_formal": len(take("v1")) - phases["calibration"],
              "v2_formal": len(take("v2")), "v3_formal": len(take("v3")),
              "v4_first": len(take("v4", phases={"first"})),
              "v4_retry": len(take("v4", phases={"retry"}))}
    totals["formal_scorable"] = sum(totals.values())
    require(totals["formal_scorable"] == 1052, "Wrong four-round formal denominator")
    totals.update(v1_calibration=phases["calibration"],
                  earlier_calibration_recorded=sum(provenance["early_calibration_recorded"].values()))
    summary = {"design": provenance, "totals": totals, "v1": {}, "v2": {}, "v3": {}, "v4": {}, "probe": {}}
    for m in MODELS:
        main = {a: take("v1", m, a, {"pilot", "core"}) for a in "BC"}
        anchor = take("v1", m, "A", {"anchor"})
        vb = {a: take("v1", m, a, {"verifier"}) for a in "BC"}
        cal = take("v1", m, "A", {"calibration"})
        require(len(cal) == 6 and len(anchor) == 18 and all(len(main[a]) == 54 and len(vb[a]) == 18 for a in "BC"), "Wrong v1 cell sizes")
        require(index(main["B"]).keys() == index(main["C"]).keys(), "Unmatched v1 B/C")
        require(index(anchor).keys() == index(vb["B"]).keys() == index(vb["C"]).keys() <= index(main["B"]).keys(), "Wrong anchor subset")
        matched = {a: [x for x in main[a] if (x["item"], x["repeat"]) in index(anchor)] for a in "BC"}
        summary["v1"][m] = {"calibration": cell(cal), "main": {a: cell(block) for a, block in main.items()},
            "anchor_subset_no_tool": {"A": cell(anchor), **{a: cell(block) for a, block in matched.items()}},
            "verifier_later": {a: cell(block) for a, block in vb.items()},
            "main_C_minus_B": compare(main["B"], main["C"]),
            "anchor_C_minus_A": compare(anchor, matched["C"])}

    for r in ("v2", "v3"):
        for m in MODELS[:2]:
            blocks = {a: take(r, m, a) for a in "ABC"}
            require(all(len(x) == 36 for x in blocks.values()) and
                index(blocks["A"]).keys() == index(blocks["B"]).keys() == index(blocks["C"]).keys(), "Wrong v2/v3 matched cells")
            hard = {a: [x for x in v if x["level"] == "hard"] for a, v in blocks.items()}
            require(all(len(x) == 24 for x in hard.values()), "Wrong hard-item subset")
            h = defaultdict(int)
            for x in hard["A"]: h[x["item"]] -= correct(x)
            for x in hard["C"]: h[x["item"]] += correct(x)
            summary[r][m] = {"all": {a: cell(v) for a, v in blocks.items()},
                "hard": {a: cell(v) for a, v in hard.items()},
                "contrasts": {f"{a}-{b}": compare(blocks[b], blocks[a]) for a,b in ("CA", "CB", "BA")},
                "hard_C_minus_A_by_item": by_unit([Fraction(v, 3) for _, v in sorted(h.items())], 20261209)}

    for m in MODELS[:2]:
        a, b, c = (take("v4", m, arm) for arm in "ABC")
        miss = [x for x in a if not correct(x)]
        require(len(a) == 36 and len(b) == len(c) == len(miss) and
                index(miss).keys() == index(b).keys() == index(c).keys(), "Retry not paired to exactly one failed first")
        delta = dict.fromkeys(sorted({x["item"] for x in a}), 0)
        for x in b: delta[x["item"]] -= correct(x)
        for x in c: delta[x["item"]] += correct(x)
        q = compare(b, c)
        summary["v4"][m] = {"first": cell(a), "plain_retry": cell(b), "hint_retry": cell(c),
            "C_minus_B_paired": q, "C_minus_B_all_first_pp": round(100 * sum(delta.values()) / len(a), 2),
            "two_stage_correct": {arm: sum(map(correct, a)) + sum(map(correct, retry)) for arm,retry in (("B",b),("C",c))},
            "two_stage_delta_by_item": by_unit([Fraction(x, 3) for x in delta.values()], 84071, scale_inside=True)}
    probe = take("probe")
    for m in MODELS[:2]:
        summary["probe"][m] = {arm: cell(take("probe", m, arm)) for arm in ("N", "C", "W", "F", "H", "D", "DC")}
        require(all(x["attempts"] == 3 for x in summary["probe"][m].values()), "Wrong probe cell denominator")
    summary["probe"]["total"] = cell(probe)
    require(summary["probe"]["total"]["scorable"] == 37 and
            Counter(x["outcome"] for x in probe if x["outcome"] in EXCLUDED) == {"unconfirmed": 2, "parameter_rejected": 3}, "Wrong probe exclusions")
    return summary


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true", help="verify that the published summary matches the evidence")
    a = p.parse_args()
    evidence = ROOT / "outcomes.csv"
    data = summarize(read_rows(evidence), json.loads((ROOT / "provenance.json").read_text()))
    data["evidence_sha256"] = hashlib.sha256(evidence.read_bytes()).hexdigest()
    if a.check:
        require(data == json.loads((ROOT / "summary.json").read_text()), "Published summary differs from replay")
        print("PASS: 1,052 formal responses; 31 completed retry pairs; probe 37/42 scorable.")
    else:
        print(json.dumps(data, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
