"""Prepare, independently check, or verify a single-file MILP proof."""
import argparse
import os
import re
import shlex
import shutil
import subprocess
import tempfile
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED

from feasibility import tolerance
from model_io import main_guard, read_json, require, save
from project import create

VERSION = "4.5"
HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool"}


def snapshot(base):
    return {f.relative_to(base): f.read_bytes() for f in base.rglob("*") if f.is_file()}


def check_generated(work, expected):
    for rel, data in expected.items():
        path = work/rel
        require(path.is_file() and not path.is_symlink() and path.read_bytes() == data,
                f"{rel} missing or different. Check the original inputs and parameters.")
    allowed = {p.name for p in expected if p.suffix == ".lean"} | {"Derivation.lean"}
    require(all(p.name in allowed for p in work.glob("*.lean")), "unexpected extra Lean source at project root")


def check_axioms(output, name="verified_milp"):
    deps = re.findall(r"'"+name+r"' depends on axioms:\s*\[([^\]]*)\]", output)
    require(len(deps) == 1, f"missing or ambiguous {name} axiom report")
    names = {s.strip() for s in deps[0].split(",") if s.strip()}
    require(not names - ALLOWED, f"unapproved axiom dependencies {sorted(names-ALLOWED)}")
    require("declaration uses 'sorry'" not in output, "proof placeholders in build")


def compile_clean(base, real, mathlib, stack, preflight):
    env = os.environ.copy()
    env.pop("LEAN_PATH",None)
    env.pop("LEAN_SRC_PATH",None)
    def run(*cmd):
        res = subprocess.run(cmd,cwd=base,env=env,stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT,encoding="utf8",errors="replace")
        print(res.stdout,end="",flush=True)
        require(res.returncode==0, f"command failed: {cmd}")
        return res.stdout
    banner = f"MILP Lean harness v{VERSION}\n"
    print(banner, end="", flush=True)
    log = banner + run("lean","--version")
    require("version 4.19.0," in log, "use Lean 4.19.0")
    if real and mathlib:
        root = mathlib.resolve()
        libraries = [root/".lake/build/lib/lean",*sorted(root.glob(".lake/packages/*/.lake/build/lib/lean"))]
        require((libraries[0]/"Mathlib/Data/Real/Basic.olean").is_file(),
                "--mathlib-dir must point to an already built Mathlib v4.19.0 checkout")
        env["LEAN_PATH"] = os.pathsep.join(map(str,[base,*libraries]))
        mods=["Model","Reader","Inputs","Statement","Preflight"]
        if not preflight:
            mods.extend(["Derivation","Certificate"])
        for mod in mods:
            print("Checking",mod,flush=True)
            log += run("lean","-s",str(stack),"-o",mod+".olean","./"+mod+".lean")
    else:
        log += run("lake","build","Preflight" if preflight else "Certificate")
    check_axioms(log, "verified_inputs" if preflight else "verified_milp")
    return log


def package(out, generated, derivation, work, log, mps, sol, opts):
    require(out.suffix==".zip" and not out.exists(),"choose a new .zip output path")
    files = dict(generated)
    files[Path("Derivation.lean")] = derivation
    files[Path("verification.log")] = log.encode()
    for name in ("proof.md","report.md"):
        f = work/name
        require(f.is_file() and not f.is_symlink() and f.read_bytes().strip(),f"missing or empty {name}")
        files[Path(name)] = f.read_bytes()
    args = []
    for flag, path, name in [("",mps,"model.mps"),("-s",sol,"candidate.sol")]:
        if path:
            data = path.read_bytes()
            dest = "original/"+name+(".gz" if data.startswith(bytes([31,139])) else "")
            files[Path(dest)] = data
            if flag:
                args.append(flag)
            args.append(dest)
    command = shlex.join(args + opts)
    audit=read_json(work/"audit.json")
    outcome=audit.get("status_of_candidate","infeasibility")
    caution=("The supplied vector is accepted within tolerance. Only a universal objective comparison is certified. No exact primal bound or MILP optimality gap is claimed." if outcome=="tolerance_only" else "")
    encoding = ("Compact Real. Keep `data/model.tsv` beside the other generated inputs."
                if "--compact-real" in opts else "Literal.")
    files[Path("README.md")] = f"""# Reproduce this certificate with MILP Lean harness v{VERSION}

**{outcome}** {caution}

**Model representation** — {encoding}

Use Python 3.10+ and Lean 4.19.0 with Lake. From this project root run

```sh
python3 -B harness/milp.py verify {command} -o .
```

For independent assessment use a trusted copy of the harness and the original supplied files with the same flags. For mixed models Lake requires Mathlib v4.19.0. An already built checkout can be selected with `--mathlib-dir PATH`. To rebuild Lean alone use `lake build`.

The generated `Statement.lean` defines the target. The only instance-specific Lean proof source is `Derivation.lean`. See `proof.md` for the mathematical argument, `report.md` for the result, `audit.json` for input hashes, and `verification.log` for the clean build and axiom report. The trust assumptions and limitations are in `harness/README.md`.
""".encode()
    for f in [*HERE.glob("*.py"),*HERE.glob("*.md"),*HERE.glob("*.sh"),*HERE.glob("templates/*"),*HERE.glob("examples/*/*")]:
        if f.is_file() and f.suffix not in {".olean",".ilean",".pyc"}:
            files[Path("harness")/f.relative_to(HERE)]=f.read_bytes()
    out.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(out,"x",compression=ZIP_DEFLATED) as z:
        for f,data in sorted(files.items()):
            z.writestr("certificate/"+f.as_posix(),data)
    print("Packaged",out)


def main():
    parser=argparse.ArgumentParser(description=f"MILP Lean harness v{VERSION}. {__doc__}")
    parser.add_argument("--version", action="version", version=f"MILP Lean harness v{VERSION}")
    parser.add_argument("action",choices=["diagnose","prepare","check","preflight","verify"])
    parser.add_argument("mps",type=Path,help="original free-field MPS or MPS.gz")
    parser.add_argument("-s","--solution",type=Path,help="original named solution or .gz")
    parser.add_argument("--gap-percent","--gap",metavar="PERCENT",help="0.01 means 0.01%%")
    formats=parser.add_mutually_exclusive_group()
    formats.add_argument("--sparse",action="store_true",help="explicitly interpret omitted columns as zero (automatic by default)")
    formats.add_argument("--dense",action="store_true",help="reject omitted columns")
    parser.add_argument("--feasibility-tolerance","--feas-tol",default="1e-6",
                        help="absolute row, bound and integrality tolerance, exact decimal or fraction, default 1e-6")
    parser.add_argument("--compact-real", action="store_true",
                        help="store the Real-profile model in data/model.tsv. Repeat for prepare, preflight, check and verify")
    parser.add_argument("--stack-kib",type=int,default=65536,help="Lean thread stack, default 65536 KiB")
    parser.add_argument("--marker-upper",choices=["one","infinity","reject"],default="one")
    parser.add_argument("-o","--out",type=Path,default=Path("work"),help="project directory")
    parser.add_argument("--package",type=Path,help="verify only, create a new zip including proof.md and report.md")
    parser.add_argument("--mathlib-dir",type=Path,help="optional prebuilt Mathlib v4.19.0 for preflight/verify")
    a=parser.parse_args()
    require(a.action=="verify" or not a.package,"--package requires verify")
    require(a.action in ("verify","preflight") or not a.mathlib_dir,"--mathlib-dir requires verify or preflight")
    require(a.stack_kib>0,"stack size must be positive")
    require(a.action!="diagnose" or a.gap_percent is None,"diagnose does not take an objective gap")
    require(a.action!="diagnose" or not a.compact_real,
            "diagnose emits no model. Use --compact-real with prepare, preflight, check or verify.")
    tol=tolerance(a.feasibility_tolerance)
    policy="dense" if a.dense else "sparse" if a.sparse else "auto"
    work=a.out.resolve()
    fresh=not work.exists() or (work.is_dir() and not any(work.iterdir()))
    if a.action in ("prepare","diagnose"):
        require(fresh,"choose a new or empty directory")
    elif a.action!="preflight":
        require(work.is_dir(),"project directory does not exist")
    opts=["--marker-upper",a.marker_upper,"--feas-tol",str(tol),"--stack-kib",str(a.stack_kib)]
    if a.compact_real:
        opts.append("--compact-real")
    if a.gap_percent is not None:
        opts.extend(["--gap-percent",a.gap_percent])
    if policy!="auto":
        opts.append("--"+policy)
    with tempfile.TemporaryDirectory(prefix="milp-") as tmp:
        base=Path(tmp).resolve()
        report=create(base,a.mps,a.solution,a.gap_percent,policy,a.marker_upper,tol,
                      a.action=="diagnose",a.stack_kib,compact_real=a.compact_real)
        state=None
        if a.solution:
            info=read_json(base/"diagnostics.json")
            state=info["status"]
            raw=info["original"]
            print(f"Original: {info['omitted_count']} omitted as zero, {raw['violation_count']} violations, "
                  f"{raw['outside_tolerance']} outside tolerance {tol}. Largest: {raw['max_violation']}")
            print(f"Status: {state}. Using supplied values unchanged. Objective: {raw['objective']}.")
            if raw["header_matches"] is False:
                print("WARNING: header differs from the exact recomputed objective", raw["objective"])
            if state=="tolerance_only":
                print("Accepted within tolerance. Exact feasibility and a certified primal gap are not claimed.")
            if "diagnostic" in report:
                if fresh:
                    save(work/"diagnostics.json", info)
                    print("Diagnostic report:",work/"diagnostics.json")
                require(state!="rejected", info.get("reason","invalid candidate"))
                return
        files=snapshot(base)
        encoding = report.get("model_encoding", "literal")
        print("MATCH, profile", report["profile"], f"({encoding})", "—", report["goal"], flush=True)
        if a.action=="prepare" or (fresh and a.action=="preflight"):
            shutil.copytree(base,work,dirs_exist_ok=True)
            if a.action=="prepare":
                print("Generated",work,"— prove MilpProof.result in Derivation.lean. No proof checked yet.")
                return
        check_generated(work,files)
        if a.action=="check":
            print("Generated files match. Lean proof not checked.")
            return
        pre=a.action=="preflight"
        if not pre:
            path=work/"Derivation.lean"
            require(path.is_file() and not path.is_symlink(),"supply Derivation.lean")
            proof=path.read_bytes()
            (base/"Derivation.lean").write_bytes(proof)
        log=compile_clean(base,report["profile"]=="Real",a.mathlib_dir,a.stack_kib,pre)
        require(all((base/p).read_bytes()==data for p,data in files.items()),"generated files changed during compilation")
        if pre:
            print("VERIFIED verified_inputs only — no dual bound, gap, optimality or infeasibility proof checked.")
            return
        require((base/"Derivation.lean").read_bytes()==proof,"proof changed during compilation")
        print("VERIFIED verified_milp:",state or "infeasibility",flush=True)
        if a.package:
            package(a.package,files,proof,work,log,a.mps,a.solution,opts)


if __name__=="__main__":
    raise SystemExit(main_guard(main))
