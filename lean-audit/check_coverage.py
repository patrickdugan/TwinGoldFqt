"""Check the audit inventory independently of the Lean build and log parser.

The repository uses single-line, top-level names in namespace TwinGoldFqt.
This source inventory supplements Lean's transitive axiom reports.
"""
import hashlib
from pathlib import Path
import re
import sys
from collections import Counter

PDF_SHA256 = "8e99933b5341608c118005f0a9f4b3bfb9abfd68be70320e2bec905c5ffee96c"


def check_coverage(modules):
    if hashlib.sha256(Path("TwinGoldFqt.pdf").read_bytes()).hexdigest() != PDF_SHA256:
        raise SystemExit("Manuscript differs from d79c7bd")
    files = sorted(Path("TwinGoldFqt").glob("*.lean"))
    sources = Counter(p.stem for p in files)
    imports = Counter(re.findall(
        r"^import TwinGoldFqt\.([\w]+)$", Path("TwinGoldFqt.lean").read_text(), re.M
    ))
    if sources != imports or sources != Counter(modules):
        raise SystemExit("Root imports, proof files and audited modules must agree")
    declarations = Counter()
    reports = Counter()
    for path in files:
        text = path.read_text()
        declarations.update(re.findall(r"^(?:theorem|lemma) (\S+)", text, re.M))
        reports.update(re.findall(r"^#print axioms (\S+)", text, re.M))
        if re.search(r"^\s*(?:axiom|sorry|admit)\b", text, re.M):
            raise SystemExit(f"{path}: unexpected proof placeholder or axiom")
    if declarations - reports or any(count != 1 for count in reports.values()):
        raise SystemExit(f"Missing or duplicate reports, missing={declarations - reports}")
    print(f"Coverage: {len(files)} modules, {len(declarations)} theorem names, "
          f"{len(reports)} unique reports, original PDF")


if __name__ == "__main__":
    check_coverage(sys.argv[1:])
