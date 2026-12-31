"""Copy only the public proof and metadata from a local v4.5 certificate."""
import argparse
import hashlib
import json
from zipfile import ZipFile
from reproduce import instance_dir


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance")
    parser.add_argument("certificate", help="Path to a private v4.5 certificate.zip")
    parser.add_argument("--mps-url", help="Public HTTPS URL to the exact model file")
    parser.add_argument("--solution-url", help="Public HTTPS URL to the exact named solution")
    args = parser.parse_args()
    out = instance_dir(args.instance)
    with ZipFile(args.certificate) as archive:
        base = "certificate/"
        audit_bytes = archive.read(base + "audit.json")
        audit = json.loads(audit_bytes)
        log = archive.read(base + "verification.log")
        if not log.startswith(b"MILP Lean harness v4.5\n") or audit["status"] != "MATCH":
            raise SystemExit("Expected a successful v4.5 certificate.")
        proof = archive.read(base + "Derivation.lean")
        sources = {
            "statement_sha256": hashlib.sha256(archive.read(base + "Statement.lean")).hexdigest(),
            "derivation_sha256": hashlib.sha256(proof).hexdigest(),
        }
        for key, stem, ext, url in [
            ("mps", "model", ".mps", args.mps_url),
            ("solution", "candidate", ".sol", args.solution_url),
        ]:
            if key == "solution" and audit["solution_sha256"] is None:
                if url:
                    raise SystemExit("The certificate has no solution.")
                continue
            if url and not url.startswith("https://"):
                raise SystemExit("Use public HTTPS URLs or omit the URLs for local inputs.")
            if base + "original/" + stem + ext + ".gz" in archive.namelist():
                ext += ".gz"
            if base + "original/" + stem + ext not in archive.namelist():
                raise SystemExit("Missing original " + key)
            sources[key] = {"filename": args.instance + ext, "url": url}
    out.mkdir(parents=True, exist_ok=False)
    (out / "Derivation.lean").write_bytes(proof)
    (out / "audit.json").write_bytes(audit_bytes)
    (out / "sources.json").write_text(json.dumps(sources, indent=2) + "\n", encoding="utf-8")
    print(f"Created {out}. Review these files for embedded data and verify before publishing.")


if __name__ == "__main__":
    main()
