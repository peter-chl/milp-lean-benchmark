"""Reproduce one published MILP proof and keep the verifier's log."""
import argparse
import json
import os
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

from reproduce import ROOT, instance_dir

PREPARED = "Statement and audit match. Lean verification was skipped."


def add_options(parser):
    parser.add_argument("--inputs", type=Path, metavar="DIR",
                        help="use original files in DIR instead of downloading them")
    parser.add_argument("--mathlib-dir", type=Path, default=os.getenv("MATHLIB_DIR") or None,
                        metavar="DIR", help="built Mathlib v4.19.0 checkout (default: MATHLIB_DIR or Lake)")
    parser.add_argument("--prepare-only", action="store_true",
                        help="regenerate the audit and statement without running Lean")
    parser.add_argument("--output-dir", type=Path, default=Path("verification-results"),
                        metavar="DIR", help="parent of a new run directory (default: verification-results)")


def new_run(args):
    args.output_dir.mkdir(parents=True, exist_ok=True)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%SZ-")
    directory = Path(tempfile.mkdtemp(prefix=stamp, dir=args.output_dir)).resolve()
    print(f"Results in {directory}", flush=True)
    return directory


def run_one(name, args, directory, *, live=False):
    """Use reproduce.py for all regeneration, hash checks and Lean compilation."""
    started = time.monotonic()
    log = directory / f"{name}.log"
    command = [sys.executable, "-B", "-u", str(ROOT / "reproduce.py"), name]
    if args.inputs:
        command.extend(["--inputs", str(args.inputs.resolve())])
    if args.mathlib_dir:
        command.extend(["--mathlib-dir", str(args.mathlib_dir.resolve())])
    if args.prepare_only:
        command.append("--prepare-only")

    status, detail, last, code = "FAILED", "", "", None
    audit = {}
    with log.open("x", encoding="utf-8") as out:
        try:
            audit = json.loads((instance_dir(name) / "audit.json").read_bytes())
            if not isinstance(audit, dict):
                raise ValueError("Expected an object in audit.json")
            expected = ("infeasibility" if audit["solution_sha256"] is None
                        else audit["status_of_candidate"])
            with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf-8", errors="replace") as process:
                for line in process.stdout:
                    out.write(line)
                    out.flush()
                    if live:
                        print(line, end="", flush=True)
                    if line.strip():
                        last = line.strip()
                code = process.wait()
            if code != 0:
                detail = last or f"reproduce.py exited with code {code}"
            elif args.prepare_only and last == PREPARED:
                status, detail = "PREPARED", "Lean skipped"
            elif not args.prepare_only and last == f"VERIFIED verified_milp: {expected}":
                status, detail = "VERIFIED", expected
            else:
                detail = f"Missing or unexpected final verifier message: {last!r}"
        # reproduce.instance_dir uses SystemExit for an invalid directory name.
        # Record that failure without interrupting the rest of a batch.
        except (OSError, ValueError, KeyError, SystemExit) as exc:
            detail = str(exc)
        if status == "FAILED":
            print(f"FAILED {name}: {detail}", file=out)

    result = dict(instance=name, status=status, detail=detail, exit_code=code,
                  seconds=round(time.monotonic() - started, 2), log=log.name)
    if isinstance(audit, dict):
        result["requested_goal"] = audit.get("goal")
    print(f"{status}  {name}  ({result['seconds']:.2f}s)  {detail}", flush=True)
    return result


def finish(results, directory):
    results.sort(key=lambda row: row["instance"])
    counts = {key: sum(row["status"] == key for row in results)
              for key in ("VERIFIED", "PREPARED", "FAILED")}
    summary = directory / "summary.json"
    summary.write_text(json.dumps({"counts": counts, "results": results}, indent=2) + "\n",
                       encoding="utf-8")
    print(f"{counts['VERIFIED']} verified, {counts['PREPARED']} prepared only, "
          f"{counts['FAILED']} failed. Summary in {summary}")
    return 1 if counts["FAILED"] or not results else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", help="directory name under instances/ (case sensitive)")
    add_options(parser)
    args = parser.parse_args()
    if not instance_dir(args.instance).is_dir():
        parser.error("Unknown instance. Run python3 verify_all.py --list to see the available names.")
    directory = new_run(args)
    return finish([run_one(args.instance, args, directory, live=True)], directory)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except OSError as exc:
        sys.exit(str(exc))
