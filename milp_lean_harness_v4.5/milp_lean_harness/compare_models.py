"""Compare two named-milp/v1 JSON files exactly. Exit 0 equal, 1 different, 2 invalid."""
import argparse
import json
from pathlib import Path
from model_io import main_guard, read_json, require, save, summary, validate


def differences(a, b, path=()):
    if isinstance(a,dict) and isinstance(b,dict):
        for key in sorted(a.keys() | b.keys()):
            loc = path + (key,)
            if key not in a or key not in b:
                kind = "only_right" if key not in a else "only_left"
                detail = {"path":list(loc),"kind":kind}
                value = a.get(key) if key in a else b[key]
                if not isinstance(value, dict):
                    detail["value"] = value
                yield detail
            else:
                yield from differences(a[key], b[key], loc)
    elif a != b:
        yield {"kind":"changed","path":list(path),"left":a,"right":b}


def compare(left, right, limit=25):
    require(limit >= 1,"--limit must be positive")
    a, b = validate(left), validate(right)
    count, examples = 0, []
    for change in differences(a,b):
        count += 1
        if len(examples) < limit:
            examples.append(change)
    return {"status":"DIFFERENT" if count else "MATCH", "left":summary(a), "right":summary(b),
            "difference_count":count, "differences":examples, "truncated":count > len(examples)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left",type=Path)
    parser.add_argument("right",type=Path)
    parser.add_argument("--report",type=Path)
    parser.add_argument("--limit", type=int, default=25, help="maximum examples, all differences still counted")
    args = parser.parse_args()
    if args.report:
        require(args.report.resolve() not in {args.left.resolve(),args.right.resolve()},
                "report must be separate from inputs")
    report = compare(read_json(args.left),read_json(args.right),args.limit)
    if args.report:
        save(args.report,report)
    print(report["status"],"differences:",report["difference_count"])
    for diff in report["differences"]:
        print(json.dumps(diff,ensure_ascii=False))
    if report["truncated"]:
        print("Additional differences omitted. Increase --limit for more.")
    return int(report["status"] != "MATCH")


if __name__ == "__main__":
    raise SystemExit(main_guard(main))
