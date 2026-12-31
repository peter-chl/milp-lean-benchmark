"""Regenerate the original v4.5 statement and run the unmodified verifier."""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
HARNESS = ROOT / "milp_lean_harness_v4.5.zip"
HARNESS_SHA256 = "ec6ce047ec3967b639f5bb36aef7a0437ea0e2406091965a3a370998a6347ce7"


def instance_dir(name):
    if not re.fullmatch(r"[a-zA-Z0-9_][a-zA-Z0-9_.+-]*", name):
        raise SystemExit("Use an instance directory name, without a path.")
    return ROOT / "instances" / name


def check_digest(path, expected):
    digest = hashlib.sha256()
    with path.open("rb") as src:
        for chunk in iter(lambda: src.read(1024 * 1024), b""):
            digest.update(chunk)
    if digest.hexdigest() != expected:
        raise SystemExit(f"SHA-256 mismatch for {path.name}. Expected {expected}, got {digest.hexdigest()}.")
    print(f"SHA-256 OK  {path.name}", flush=True)


def get_input(folder, temp, entry, expected):
    name = entry["filename"]
    if not name or Path(name).name != name or name in (".", ".."):
        raise SystemExit("Invalid input filename.")
    target = temp / name
    if folder is not None:
        shutil.copyfile(folder / name, target)
    else:
        url = entry.get("url")
        if not url or not url.startswith("https://"):
            raise SystemExit(f"No HTTPS source for {name}. Supply --inputs DIR.")
        print(f"Fetching {name}", flush=True)
        with urllib.request.urlopen(url, timeout=120) as response, target.open("xb") as out:
            shutil.copyfileobj(response, out)
    check_digest(target, expected)
    return str(target)


def options(audit):
    args = ["--marker-upper", audit["marker_upper"], "--stack-kib", str(audit["stack_kib"])]
    if audit.get("model_encoding") == "compact-real-v1":
        args.append("--compact-real")
    if audit["solution_sha256"] is not None:
        args += ["--feas-tol", audit["feasibility_tolerance"]]
        if audit["sparse"] != "auto":
            args.append({"sparse": "--sparse", "dense": "--dense"}[audit["sparse"]])
        # gap_fraction is dimensionless. The CLI takes percent, including exact fractions.
        gap = Fraction(audit["gap_fraction"])
        if gap:
            args += ["--gap-percent", str(100 * gap)]
    return args


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance")
    parser.add_argument("--inputs", type=Path, help="Read the named input files locally instead of downloading")
    parser.add_argument("--mathlib-dir", type=Path, help="Prebuilt Mathlib v4.19.0 for Real projects")
    parser.add_argument("--prepare-only", action="store_true", help="Check generation without running Lean")
    args = parser.parse_args()
    folder = instance_dir(args.instance)
    audit = json.loads((folder / "audit.json").read_bytes())
    sources = json.loads((folder / "sources.json").read_bytes())
    check_digest(HARNESS, HARNESS_SHA256)
    check_digest(folder / "Derivation.lean", sources["derivation_sha256"])
    with tempfile.TemporaryDirectory(prefix="milp-reproduce-") as tmp:
        root = Path(tmp)
        with ZipFile(HARNESS) as archive:
            archive.extractall(root / "tools")
        cmd = [sys.executable, "-B", str(root / "tools/milp_lean_harness/milp.py")]
        project = root / "project"
        inputs = root / "inputs"
        inputs.mkdir()
        files = [get_input(args.inputs, inputs, sources["mps"], audit["input_sha256"])]
        if audit["solution_sha256"] is not None:
            files += ["-s", get_input(args.inputs, inputs, sources["solution"], audit["solution_sha256"])]
        flags = options(audit)
        print("Generation flags", *flags, flush=True)
        common = files + flags + ["-o", str(project)]
        subprocess.run(cmd + ["prepare"] + common, check=True)
        if json.loads((project / "audit.json").read_bytes()) != audit:
            raise SystemExit("Regenerated audit differs from the published audit.")
        check_digest(project / "Statement.lean", sources["statement_sha256"])
        shutil.copyfile(folder / "Derivation.lean", project / "Derivation.lean")
        if args.prepare_only:
            print("Statement and audit match. Lean verification was skipped.")
            return
        if audit["profile"] == "Real" and args.mathlib_dir:
            common += ["--mathlib-dir", str(args.mathlib_dir.resolve())]
        subprocess.run(cmd + ["verify"] + common, check=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as err:
        raise SystemExit(err.returncode)
    except (OSError, ValueError, KeyError) as err:
        raise SystemExit(str(err))
