"""Reproduce every instance in instances/ and report failures together."""
import argparse
import sys
from concurrent.futures import ThreadPoolExecutor

from verify_one import ROOT, add_options, finish, new_run, run_one


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    add_options(parser)
    parser.add_argument("--list", action="store_true", help="list instance names and exit")
    parser.add_argument("--jobs", "-j", type=int, default=1, metavar="N",
                        help="run up to N independent verifiers at once (default: 1)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    # Include incomplete submissions so missing files are reported as failures.
    names = sorted(p.name for p in (ROOT / "instances").iterdir() if p.is_dir())
    if not names:
        parser.error("No directories found under instances/")
    if args.list:
        print(*names, sep="\n")
        return 0
    directory = new_run(args)

    def run(name):
        print(f"Starting {name}", flush=True)
        return run_one(name, args, directory)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(run, names))
    return finish(results, directory)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except OSError as exc:
        sys.exit(str(exc))
