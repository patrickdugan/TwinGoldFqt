"""Compile the direct Betti application or check only its source signature.

Run after the default build. Signature mode reuses the external staging
directory from replay_bridge.sh and takes the source theorem as a binder.
Full mode builds the actual pinned imports in a separate Lake project.
Use --reuse to resume the external build from a previous staging directory.
The two companion files themselves are always recompiled in full mode.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "lean-audit"
TARGET = "LeanEval.Chowla.ChowlaDraft.ShortInterval.Betti"
BETTI = "f1b2eaaba3c3c6899e5317b551583ecb95b368d39fc265d976c079a14a018178"
CLOSURE = "f82189dcf9ca7f1c4a3f3663d6e3aec060a57bdde2d698dd582db27b443b5e03"


def require(condition, why):
    if not condition:
        raise SystemExit(why)


def verify_file(path, digest):
    require(sha256(path.read_bytes()).hexdigest() == digest, f"Source mismatch at {path}")


def closure(chowla, stacks):
    verify_file(stacks / "lakefile.toml",
                "318e1314c9c45ca3be57db820fda593486bef991c4d1abed2a87c11186f41f12")
    names = sp.check_output(["lean", "--run", AUDIT / "PrimitiveImports.lean",
                             chowla, stacks, TARGET], cwd=ROOT, text=True).splitlines()
    checksum = sha256()
    sources = set()
    for name in sorted(names):
        if name.startswith("LeanEval.Chowla."):
            file = Path(*name.split(".")[2:]).with_suffix(".lean")
            sources.add(file)
            path = chowla / file
        else:
            path = stacks / Path(*name.split(".")).with_suffix(".lean")
        checksum.update(f"{sha256(path.read_bytes()).hexdigest()}  {name}\n".encode())
    require(checksum.hexdigest() == CLOSURE, "Unexpected Betti import closure")
    print(f"Verified {len(sources)} Chowla and {len(names)-len(sources)} Stacks sources", flush=True)
    return sources, names


def signature_test(application, source):
    # The text of the binder, including its universes and implicit arguments,
    # comes from the SHA-256 checked external file. No proof body is assumed.
    head = source.split("theorem exists_betti_bound ", 1)[1].split(" := by", 1)[0]
    binders, result = head.split(" :\n    ∃ β", 1)
    binder = f"variable (sourceBound : ∀ {binders},\n    ∃ β{result})\ninclude sourceBound\n"
    return (application.replace("theorem interval_betti_from_chowla", binder +
                                "theorem interval_betti_from_chowla")
            .replace("ChowlaAndTwinPrimeOverFqT.exists_betti_bound", "sourceBound")
            .replace("interval_betti_from_chowla K hodd", "interval_betti_from_chowla K sourceBound hodd")
            .replace("twin_and_goldbach_from_chowla K p hf", "twin_and_goldbach_from_chowla K sourceBound p hf")
            .replace("_from_chowla", "_of_source_signature"))


def project(work, stacks, chowla, files):
    lib = work / "LeanEval/Chowla"
    for file in files:
        (lib / file).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(chowla / file, lib / file)
    (work / ".lake").mkdir()
    (work / ".lake/packages").symlink_to(ROOT / ".lake/packages")
    # Use the pinned companion manifest, with only the local Stacks package added.
    (work / "Stacks").symlink_to(stacks)
    shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
    (work / "lakefile.toml").write_text((ROOT / "lakefile.toml").read_text() +
        '\n[[require]]\nname = "Stacks"\npath = "Stacks"\n\n[[lean_lib]]\nname = "LeanEval"\n')
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    manifest["packages"].insert(0, dict(type="path", scope="", dir="Stacks", name="Stacks",
        manifestFile="lake-manifest.json", inherited=False, configFile="lakefile.toml"))
    (work / "lake-manifest.json").write_text(json.dumps(manifest))


def build_external(work, flags, targets, compact):
    cmd = ["lake", *flags, "build", TARGET, *targets]
    if not compact:
        return sp.run(cmd, cwd=work).returncode

    # Lake writes a setup file for every Lean invocation, containing the entire
    # transitive import table. Only discard new files after Lake writes the
    # corresponding successful trace. Keep all compiler outputs and hashes.
    started = time.time_ns()
    build = work / ".lake/build"
    with sp.Popen(cmd, cwd=work) as proc:
        while True:
            try:
                proc.wait(timeout=10)
            except sp.TimeoutExpired:
                pass
            for setup in (build / "ir/LeanEval").rglob("*.setup.json"):
                name = str(setup.relative_to(build / "ir")).removesuffix(".setup.json")
                trace = build / "lib/lean" / (name + ".trace")
                if trace.is_file() and started <= setup.stat().st_mtime_ns <= trace.stat().st_mtime_ns:
                    setup.unlink()
            if proc.returncode is not None:
                return proc.returncode


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("chowla", type=Path)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--signature", type=Path, metavar="STAGE")
    modes.add_argument("--full", type=Path, metavar="STACKS")
    modes.add_argument("--preflight", type=Path, metavar="STACKS")
    parser.add_argument("--reuse", type=Path, metavar="STAGE",
                        help="Reuse an earlier external Lake build with the same pins")
    parser.add_argument("--compact", action="store_true",
                        help="Discard temporary setup files after each successful Chowla build")
    args = parser.parse_args()
    if args.compact and not args.full:
        parser.error("--compact requires --full")
    if args.signature and args.reuse:
        parser.error("--reuse is for --full and --preflight only")
    chowla = args.chowla.resolve()
    betti = chowla / "ChowlaDraft/ShortInterval/Betti.lean"
    verify_file(betti, BETTI)
    work = Path(tempfile.mkdtemp())
    print("Staging and logs in", work, flush=True)
    files = set()
    for line in (AUDIT / "chowla35.sha256").read_text().splitlines():
        digest, file = line.split()
        verify_file(chowla / file, digest)
        files.add(Path(file))
        if args.signature:
            verify_file(args.signature / "LeanEval/Chowla" / file, digest)
    bridge = (AUDIT / "ExternalBridge.lean").read_text()
    application = (AUDIT / "BettiBridge.lean").read_text()
    if args.signature:
        print("SIGNATURE ONLY. The Betti proof is an explicit hypothesis.", flush=True)
        application = signature_test(application, betti.read_text())
        stage = args.signature.resolve()
        module = "SignatureBridge"
    else:
        stacks = (args.full or args.preflight).resolve()
        files.update(closure(chowla, stacks)[0])
        project(work, stacks, chowla, files)
        if args.reuse:
            # Always stage freshly verified sources. Only the Lake outputs are shared.
            previous = args.reuse.resolve()
            for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                require((previous / name).read_bytes() == (work / name).read_bytes(),
                        f"Cannot reuse a stage with a different {name}")
            build = previous / ".lake/build"
            require(build.is_dir(), "Missing Lake build directory")
            (work / ".lake/build").symlink_to(build)
        targets = [s.split()[1] for s in bridge.splitlines() if s.startswith("import LeanEval.")]
        flags = ["--no-build", "--try-cache"] if args.preflight else []
        if build_external(work, flags, targets, args.compact):
            raise SystemExit("Betti dependencies unavailable. The direct theorem was not checked.")
        if args.preflight:
            print("Preflight only. The theorem has not been checked.")
            return
        stage = work
        module = "BettiBridge"

    target_dir = work / "TwinGoldFqt"
    target_dir.mkdir()
    paths = sp.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    extra = [stage / ".lake/build/lib/lean"]
    if args.full:
        # Keep the original module boundaries. The private output directory
        # contains a fresh ExternalBridge and the default project it imports.
        output = work / "checked"
        shutil.copytree(ROOT / ".lake/build/lib/lean/TwinGoldFqt", output / "TwinGoldFqt")
        extra = [output, *extra, stacks / ".lake/build/lib/lean"]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([*map(str, extra), paths]))

    def compile_module(name, text):
        source = target_dir / (name + ".lean")
        source.write_text(text)
        cmd = ["lean", "-R", work]
        if args.full:
            cmd += ["-o", output / "TwinGoldFqt" / (name + ".olean")]
        log_path = work / (name + ".log")
        with log_path.open("w") as log:
            result = sp.run([*cmd, source], cwd=ROOT, env=env, stdout=log, stderr=sp.STDOUT)
        require(result.returncode == 0, f"Lean failed. Inspect {log_path}")

    if args.full:
        compile_module("ExternalBridge", bridge)
        compile_module(module, application)
        modules = ["ExternalBridge", module]
    else:
        body = application.split(f"import {TARGET}\n", 1)[1]
        compile_module(module, "import TwinGoldFqt.StatementAudit\n" + bridge + body)
        modules = [module]
    sp.run(["python3", AUDIT / "check_axioms.py", *modules], cwd=work, check=True)


if __name__ == "__main__":
    run()
