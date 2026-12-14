"""Restore only the Stacks modules imported by the pinned ShortInterval.Betti.

Uses AxiomMath's public Lake cache format. Requires an empty Stacks build
directory so a partial local build cannot leave stale .hash files behind.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess as sp
import tempfile

from replay_betti import AUDIT, ROOT, closure, require, verify_file

REV = "c496df0d9beea9deaeabcea8492605f9a0a2313b"
BASE = "https://stacks-cache.axiommath.workers.dev/lake"
PREFIX = (BASE + "/revisions/AxiomMath/Stacks/pt/x86_64-unknown-linux-gnu/"
          "tc/leanprover--lean4---v4.35.0/" + REV)
INDEX = "1101a768b4370a2cff2c0bf97f4d65eac2bc2f2bb02633626040915f61d25058"
MAPPING = "f76680d9eba42003b6575346dc69bd1487f8c81e8f081a8af1ae7f50e3fe3afc"


def inventory(tmp, names):
    for suffix, digest in [(".jsonl", MAPPING), (".modules.jsonl", INDEX)]:
        path = tmp / (REV + suffix)
        sp.run(["curl", "-fsSL", "--retry", "3", "-o", path, PREFIX + suffix], check=True)
        verify_file(path, digest)
    mapping = dict(map(json.loads, (tmp / (REV + ".jsonl")).read_text().splitlines()[1:]))
    wanted = {name.replace(".", "/") for name in names if name.startswith("Stacks")}
    selected = []
    with (tmp / (REV + ".modules.jsonl")).open() as source:
        for key, name, file in map(json.loads, source):
            if name in wanted:
                require(mapping[key] == file and re.fullmatch(r"[0-9a-f]{16}\.ltar", file),
                        f"Unmatched artifact for {name}")
                selected.append((key, name, file))
    require(len(selected) == len(wanted) == 20935 and {n for _, n, _ in selected} == wanted,
            "Missing or duplicate Stacks modules")
    return selected


def restore_batch(build, entries):
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        artifacts = sorted({file for _, _, file in entries})
        requests = "".join(
            f'url = "{BASE}/artifacts/AxiomMath/Stacks/{file[:-5]}.art"\noutput = "{file}"\n'
            for file in artifacts)
        sp.run(["curl", "-fsSL", "--parallel", "--parallel-max", "32", "--retry", "4",
                "--retry-all-errors", "--max-time", "90", "--config", "-"],
               input=requests, text=True, cwd=tmp, check=True)
        sp.run(["lean", "--run", AUDIT / "ArtifactHashes.lean", *(tmp / f for f in artifacts)],
               cwd=ROOT, check=True)
        spec = []
        for key, name, file in entries:
            paths = [build / folder / Path(name).parent for folder in ("lib/lean", "ir")]
            for path in paths:
                path.mkdir(parents=True, exist_ok=True)
            spec.append(dict(file=str(tmp / file), base=list(map(str, paths)), hash=key))
        sp.run(["leantar", "-x", "-j", "-"], input=json.dumps(spec), text=True, check=True)
        for key, name, _ in entries:
            path = build / "lib/lean" / name
            require(path.with_suffix(".olean").is_file() and
                    json.loads(path.with_suffix(".trace").read_text())["depHash"] == key,
                    f"Failed to restore {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("chowla", type=Path)
    parser.add_argument("stacks", type=Path)
    args = parser.parse_args()
    stacks = args.stacks.resolve()
    lake = stacks / ".lake"
    require(not (lake / "build").exists(), "Use a fresh copy of the pinned Stacks sources")
    require("x86_64-unknown-linux-gnu" in sp.check_output(["lean", "--version"], text=True)
            and (ROOT / "lean-toolchain").read_bytes() == (stacks / "lean-toolchain").read_bytes(),
            "Expected the pinned Lean 4.35.0 Linux x86-64 toolchain")
    _, names = closure(args.chowla.resolve(), stacks)
    lake.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=lake) as directory:
        tmp = Path(directory)
        entries = inventory(tmp, names)
        build = tmp / "build"
        for i in range(0, len(entries), 800):
            batch = entries[i:i+800]
            restore_batch(build, batch)
            print(f"Verified and restored {i+len(batch)}/{len(entries)}", flush=True)
        build.rename(lake / "build")
    print("Stacks cache restored. Run replay_betti.py --full to check the actual application.")


if __name__ == "__main__":
    main()
