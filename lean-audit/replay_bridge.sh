#!/usr/bin/env bash
# Run from the TwinGoldFqt checkout. The default project stays independent of LeanEval.
set -euo pipefail
src=$(realpath "${1:?Pass stacks/LeanEval/Chowla from LeanEval-solutions 88fe48fb}")
root=$PWD
audit=$root/lean-audit
work=$(mktemp -d)
printf 'Staging and logs in %s\n' "$work"
lake build TwinGoldFqt.ExpansionAssembly
mkdir -p "$work/.lake" "$work/LeanEval/Chowla" "$work/TwinGoldFqt"
ln -s "$root/.lake/packages" "$work/.lake/packages"
cp lean-toolchain lakefile.toml lake-manifest.json "$work/"
printf '\n[[lean_lib]]\nname = "LeanEval"\n' >> "$work/lakefile.toml"
# Copy exactly the source closure, without external .oleans or project scripts.
while read -r hash file; do
  install -D -m 644 "$src/$file" "$work/LeanEval/Chowla/$file"
done < "$audit/chowla35.sha256"
(
  cd "$work/LeanEval/Chowla"
  sha256sum --check --quiet "$audit/chowla35.sha256"
)
(
  cd "$work"
  lake build LeanEval.Chowla.ChowlaDraft.PrimeProgressionBound \
    LeanEval.Chowla.ChowlaDraft.ShortInterval.NormCharacter \
    LeanEval.Chowla.ChowlaDraft.ShortInterval.NormPolynomial \
    LeanEval.Chowla.ChowlaDraft.ReciprocalCancellation 2>&1 | tee build.log
)
cp "$audit/ExternalBridge.lean" "$work/TwinGoldFqt/"
lake env bash -c 'export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  lean "$1/TwinGoldFqt/ExternalBridge.lean"' _ "$work" 2>&1 | tee "$work/ExternalBridge.log"
(cd "$work" && python3 "$audit/check_axioms.py" ExternalBridge)
