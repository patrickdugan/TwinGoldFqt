"""Replay the direct proof using Lean public modules in an isolated project.

Unlike replay_betti.py --full, this mode changes import visibility. It verifies
the pins first and checks that reversing the header edits recovers every byte.
Run after the default build. See TGFQ-ASTRA-01.md for the two source pins.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile
import time

from replay_betti import AUDIT, ROOT, closure, project, require, verify_file

BRIDGES = ("ExternalBridge", "BettiBridge", "PairMeaning")
SECTION = b"\n@[expose] public section\n"


def public_source(source):
    if re.search(rb"^module\b", source, re.M):
        return source
    imports = list(re.finditer(rb"^import [^\n]*\n", source, re.M))
    require(imports, "Expected imports in each legacy source")
    end = imports[-1].end()
    header = re.sub(rb"^import ", b"public import ", source[:end], flags=re.M)
    staged = b"module\n" + header + SECTION + source[end:]
    prefix, body = staged.removeprefix(b"module\n").split(SECTION, 1)
    recovered = re.sub(rb"^public import ", b"import ", prefix, flags=re.M) + body
    require(recovered == source, "Non-reversible module header")
    return staged


def stage(work, chowla, stacks, reuse):
    files, _ = closure(chowla, stacks)
    for line in (AUDIT / "chowla35.sha256").read_text().splitlines():
        digest, file = line.split()
        verify_file(chowla / file, digest)
        files.add(Path(file))
    project(work, stacks, chowla, files)
    if reuse:
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            require((reuse / name).read_bytes() == (work / name).read_bytes(),
                    f"Different project settings in {name}")
        build = reuse.resolve() / ".lake/build"
        require(build.is_dir(), "Missing build directory")
        (work / ".lake/build").symlink_to(build)
    sources = {Path("LeanEval/Chowla") / f: chowla / f for f in files}
    sources.update({p.relative_to(ROOT): p for p in (ROOT / "TwinGoldFqt").glob("*.lean")})
    for name in BRIDGES:
        sources[Path(f"TwinGoldFqt/{name}.lean")] = AUDIT / f"{name}.lean"
    (work / "TwinGoldFqt").mkdir()
    changed = 0
    with (work / "sources.sha256").open("w") as index:
        for name, path in sorted(sources.items()):
            original = path.read_bytes()
            public = public_source(original)
            changed += public != original
            (work / name).write_bytes(public)
            index.write(f"{sha256(original).hexdigest()}  {sha256(public).hexdigest()}  {name}\n")
    require(len(sources) == 565 and changed == 181, "Unexpected module inventory")
    print(f"Staged {len(sources)} sources with {changed} reversible header edits", flush=True)


def build_and_audit(work):
    modules = sorted(p.stem for p in (work / "TwinGoldFqt").glob("*.lean"))
    reports = {name: [] for name in modules}
    report = re.compile(r"info: TwinGoldFqt/(\w+)\.lean:\d+:\d+: ('TwinGoldFqt\..+)")
    started = time.time_ns()
    with (work / "build.log").open("w") as log:
        with sp.Popen(["lake", "build", *("TwinGoldFqt." + m for m in modules)], cwd=work,
                      stdout=sp.PIPE, stderr=sp.STDOUT, text=True) as proc:
            for line in proc.stdout:
                log.write(line)
                if match := report.fullmatch(line.rstrip()):
                    reports[match[1]].append(match[2])
                if " Built " in line or line.startswith(("error:", "Build completed")):
                    print(line.rstrip(), flush=True)
                if match := re.search(r" Built ((?:LeanEval|TwinGoldFqt)\.[\w.]+) ", line):
                    # Drop only the setup data created for this completed compiler invocation.
                    base = work / ".lake/build"
                    rel = match[1].replace(".", "/")
                    setup = base / "ir" / (rel + ".setup.json")
                    trace = base / "lib/lean" / (rel + ".trace")
                    if (trace.is_file() and setup.is_file() and
                            started <= setup.stat().st_mtime_ns <= trace.stat().st_mtime_ns):
                        setup.unlink()
            require(proc.wait() == 0, f"Build failed. See {work}/build.log")
    for name in modules:
        (work / (name + ".log")).write_text("\n".join(reports[name]) + "\n")
    sp.run(["python3", AUDIT / "check_axioms.py", *modules], cwd=work, check=True)


def replay_proofs(work):
    # Replay each target's private proof terms against the same public
    # imports as the compiler. Use a separate process for each large import.
    targets = ("LeanEval.Chowla.ChowlaDraft.ShortInterval.Betti",
               *("TwinGoldFqt." + name for name in BRIDGES))
    for target in targets:
        # Regenerate the artifact map in this stage even when reusing a build.
        # A previous stage's setup may point to a different source directory.
        src = target.replace(".", "/") + ".lean"
        setup = work / (target + ".setup.json")
        with setup.open("w") as out, (work / "setup.log").open("a") as log:
            sp.run(["lake", "setup-file", src], cwd=work, stdout=out, stderr=log, check=True)
        sp.run(["lake", "env", "lean", "--run", AUDIT / "ReplayPublic.lean", target, setup],
               cwd=work, check=True)
        setup.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("chowla", type=Path)
    parser.add_argument("stacks", type=Path)
    parser.add_argument("--reuse", type=Path, help="Previous public replay stage")
    parser.add_argument("--kernel", action="store_true",
                        help="Replay Betti, both bridges and the ordered counts over their imports")
    args = parser.parse_args()
    work = Path(tempfile.mkdtemp())
    print("Public replay in", work, flush=True)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    stage(work, args.chowla.resolve(), args.stacks.resolve(), args.reuse)
    build_and_audit(work)
    if args.kernel:
        replay_proofs(work)


if __name__ == "__main__":
    main()
