"""Fail closed on missing or unexpected printed Lean axiom dependencies."""
import re
import sys
from pathlib import Path

ALLOW = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = re.compile(r"^#print axioms ([A-Za-z0-9_.]+)\s*$", re.M)
REPORT = re.compile(
    r"'(TwinGoldFqt\.[A-Za-z0-9_.]+)' "
    r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
)


def check(module: str) -> int:
    source = Path(f"TwinGoldFqt/{module}.lean").read_text(encoding="utf-8")
    log = Path(f"{module}.log").read_text(encoding="utf-8")
    expected = {f"TwinGoldFqt.{name}" for name in EXPECTED.findall(source)}
    if not expected:
        raise SystemExit(f"{module}: no expected axiom reports")
    if re.search(r"\bsorryAx\b|declaration uses .sorry.", log):
        raise SystemExit(f"{module}: placeholder dependency")
    seen = {}
    for name, raw in REPORT.findall(log):
        if name in seen:
            raise SystemExit(f"{module}: repeated report for {name}")
        axioms = {a.strip() for a in raw.split(",") if a.strip()}
        if axioms - ALLOW:
            raise SystemExit(f"{name}: disallowed axioms {axioms - ALLOW}")
        seen[name] = axioms
    if expected != set(seen):
        raise SystemExit(f"{module}: missing={expected - set(seen)}, extra={set(seen) - expected}")
    print(f"{module}: {len(seen)} audited declarations, standard axioms only")
    return len(seen)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("specify modules")
    print(f"PASS: {sum(check(m) for m in sys.argv[1:])} axiom reports")
