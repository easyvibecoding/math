"""Local CLI and JSON entry point for finite sentiment stability checks."""

import argparse
from itertools import islice
import json
from pathlib import Path
import re
import sys

from replacements import Query, make_plan
from runtime import BertRuntime, DEFAULT_MODEL_DIR, MODEL, REVISION, fetch_assets


DEFAULT_BUDGET = 128
SCAN_WINDOW = 32
STABLE = (
    "The movie was excellent and genuinely enjoyable.",
    {"1": ["This", "That"], "2": ["film", "feature"], "6": ["really", "truly"]},
)
FLIP = ("The movie was good and fun.", {"4": ["uneven"], "6": ["slow."]})
DEMOS = {"stable": (*STABLE, None), "flip": (*FLIP, None), "unknown": (*FLIP, 1)}


def examine(query, runtime, *, budget=DEFAULT_BUDGET, method="auto", complete=False, packed=False):
    """Spend budget on nonbase representatives and count all represented assignments."""
    if budget is not None and budget < 0:
        raise ValueError("預算必須是非負整數或 all。")
    costs = query.counts_by_distance()
    total = sum(costs)
    plan = make_plan(query, method)
    candidates = plan.candidates()
    base = next(candidates)
    (original,), forward_calls = runtime.score([base.text], packed=packed)
    weakest_margin = original.margin_to(original.label)
    visited = 1
    covered = base.size
    witness = None
    remaining = plan.representatives - 1
    if budget is not None:
        remaining = min(remaining, budget)
    while remaining:
        block = list(islice(candidates, min(SCAN_WINDOW, remaining)))
        if not block:
            raise ArithmeticError("搜尋代表數與組合計數不一致。")
        scores, calls = runtime.score([candidate.text for candidate in block], packed=packed)
        forward_calls += calls
        visited += len(block)
        remaining -= len(block)
        for candidate, score in zip(block, scores, strict=True):
            covered += candidate.size
            weakest_margin = min(weakest_margin, score.margin_to(original.label))
            if witness is None and score.label != original.label:
                distance = len(candidate.edits)
                witness = {
                    "text": candidate.text, "changes": candidate.changes(),
                    "score": score.describe(), "minimum_changed_positions": distance,
                    "smaller_assignments_verified": sum(costs[:distance]),
                }
        if witness is not None and not complete:
            break
    status = "stable" if covered == total else "unknown"
    if witness is not None:
        status = "flip"
    return {
        "status": status,
        "query": query.describe(),
        "runtime": runtime.describe(packed=packed),
        "original": original.describe(),
        "coverage": {
            "checked_assignments": covered, "total_assignments": total,
            "checked_representatives": visited, "total_representatives": plan.representatives,
            "forward_calls_including_original": forward_calls,
            "budget_nonbase_representatives": budget,
        },
        "witness": witness,
        "lowest_checked_margin_for_original_label": weakest_margin,
        "method": plan.method,
        "method_reason": plan.reason,
    }


def read_budget(text):
    if text == "all":
        return None
    if re.fullmatch(r"[0-9]+", text):
        return int(text)
    raise ValueError("預算必須是非負整數或 all。")


def read_case(path):
    def unique_keys(pairs):
        fields = {}
        for key, value in pairs:
            if key in fields:
                raise ValueError(f"JSON 有重複的欄位或位置 {key!r}。請把同一位置的選項放在同一陣列。")
            fields[key] = value
        return fields

    case = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_keys)
    if not isinstance(case, dict) or not {"sentence", "replacements"}.issubset(case):
        raise ValueError("JSON 需要 sentence 和 replacements 兩個欄位。")
    return case["sentence"], case["replacements"]


def describe_score(score):
    names = {"POSITIVE": "正面", "NEGATIVE": "負面"}
    logits = score["logits"]
    return (f'{names[score["label"]]}（{score["label"]}）'
            f'，分數差 {score["logit_margin"]:.6f}'
            f'（正面 logit {logits["POSITIVE"]:+.6f}，'
            f'負面 logit {logits["NEGATIVE"]:+.6f}）')


def show(result):
    query = result["query"]
    coverage = result["coverage"]
    status = {"stable": "全數核對，分類穩定", "flip": "找到翻轉", "unknown": "預算內未判定"}
    print(f'\n{status[result["status"]]}')
    print(f'原句　{query["sentence"]}')
    print(f'原分類　{describe_score(result["original"])}')
    print("允許替換（每處都可以保留原文）")
    for site in query["sites"]:
        alternatives = " / ".join(repr(value) for value in site["alternatives"])
        print(f'  {site["position"]}　{site["original"]!r} → {alternatives}')
    if not query["sites"]:
        print("  只含原句")
    print(f'覆蓋　{coverage["checked_assignments"]:,} / {coverage["total_assignments"]:,}'
          f' 個選項組合，實際推論 {coverage["checked_representatives"]:,} 個代表（含原句）')
    witness = result["witness"]
    if witness:
        print(f'反例　{witness["text"]}')
        print(f'反例分類　{describe_score(witness["score"])}')
        edits = "、".join(f'{item["position"]} {item["before"]!r} → {item["after"]!r}'
                          for item in witness["changes"])
        print(f'最少改 {witness["minimum_changed_positions"]} 處（{edits}）'
              f'。改得更少的 {witness["smaller_assignments_verified"]:,} 種組合已核對。')
    budget = coverage["budget_nonbase_representatives"]
    if budget is not None:
        print(f"推論預算　最多 {budget:,} 個替換代表，原句另算")
    if result["method"] == "case-partition":
        print("搜尋方法　合併固定 tokenizer 會讀成同一句的大小寫選項")
    else:
        print("搜尋方法　批次逐一核對")
    print(f"適用範圍　以上選項與固定 CPU 模型 {MODEL}@{REVISION[:12]}")


def custom_query():
    sentence = input("輸入英文原句\n> ")
    if not sentence.strip():
        raise ValueError("請輸入含文字的原句。")
    print("　".join(f"{index}={word}" for index, word in enumerate(sentence.split(), 1)))
    print("逐行輸入位置與允許替換，例如 4=uneven|dull。空白行結束。")
    replacements = {}
    while line := input("> "):
        number, separator, alternatives = line.partition("=")
        if not separator:
            raise ValueError("請使用 位置=替換1|替換2 的格式。")
        replacements.setdefault(number.strip(), []).extend(alternatives.split("|"))
    budget = input(f"替換代表預算，直接 Enter 用 {DEFAULT_BUDGET}，輸入 all 核對全部\n> ").strip()
    return Query.parse(sentence, replacements), read_budget(budget) if budget else DEFAULT_BUDGET


def interactive(runtime, method):
    print("英文影評分類穩定性檢查器")
    print("輸入自選的改動範圍，觀察模型分類是否翻轉。")
    while True:
        print("\n1 全數穩定　2 最少兩處才翻轉　3 預算不足　4 輸入自己的句子　q 離開")
        choice = input("> ").strip().lower()
        if choice in ("", "q"):
            return
        try:
            if choice == "4":
                query, budget = custom_query()
            elif choice in ("1", "2", "3"):
                sentence, replacements, budget = DEMOS[("stable", "flip", "unknown")[int(choice) - 1]]
                query = Query.parse(sentence, replacements)
            else:
                print("請輸入 1、2、3、4 或 q。")
                continue
            show(examine(query, runtime, budget=budget, method=method))
        except ValueError as error:
            print(error, file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description="用固定 Tiny BERT 檢查有限替換的英文影評分類。")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--demo", choices=DEMOS, help="執行可重跑的示範")
    mode.add_argument("--case", type=Path, help="從 JSON 讀取 sentence 與 replacements")
    mode.add_argument("--fetch-model", action="store_true", help="下載並核對固定版模型檔案")
    parser.add_argument("--model-dir", type=Path, default=DEFAULT_MODEL_DIR)
    parser.add_argument("--budget", help="最多推論的替換代表數，或 all")
    parser.add_argument("--method", choices=("auto", "exhaustive"), default="auto")
    parser.add_argument("--json", action="store_true", help="輸出可機讀結果，搭配 --demo 或 --case")
    args = parser.parse_args()
    if (args.json or args.budget is not None) and not (args.case or args.demo):
        parser.error("--json 和 --budget 請搭配 --demo 或 --case")
    try:
        if args.fetch_model:
            fetch_assets(args.model_dir)
            print(f"模型與 tokenizer 的四個檔案已通過 SHA-256 核對　{args.model_dir}")
            return 0
        if args.demo:
            sentence, replacements, budget = DEMOS[args.demo]
        elif args.case:
            sentence, replacements = read_case(args.case)
            budget = DEFAULT_BUDGET
        else:
            print("正在載入固定的本機 Tiny BERT…", flush=True)
            interactive(BertRuntime(args.model_dir), args.method)
            return 0
        query = Query.parse(sentence, replacements)
        if args.budget is not None:
            budget = read_budget(args.budget)
        result = examine(query, BertRuntime(args.model_dir), budget=budget, method=args.method)
        if args.json:
            print(json.dumps(result, ensure_ascii=False, indent=2))
        else:
            show(result)
    except (ValueError, OSError, ArithmeticError, ImportError) as error:
        print(f"執行中止　{error}", file=sys.stderr)
        return 2
    except (EOFError, KeyboardInterrupt):
        print()
        return 0
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
