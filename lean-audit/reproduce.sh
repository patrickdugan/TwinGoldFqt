#!/usr/bin/env bash
# Run from the repository root. Keep logs outside the checkout.
set -euo pipefail
logs=$(mktemp -d)
printf 'Logs in %s\n' "$logs"
export PYTHONDONTWRITEBYTECODE=1
python3 lean-audit/crt_check.py
python3 lean-audit/local_means_check.py
node lean-audit/resultant_check.js
python3 lean-audit/euler_uniform_check.py
node lean-audit/pellet_extension_check.js
node lean-audit/fiber_pointwise_check.js
node lean-audit/fiber_specialization_check.js
node lean-audit/goldbach_long_check.js
python3 lean-audit/gate_check.py

mapfile -t modules < <(sed -n 's/^import TwinGoldFqt\.//p' TwinGoldFqt.lean)
python3 lean-audit/check_coverage.py "${modules[@]}"
lake build 2>&1 | tee "$logs/build.log"
for module in "${modules[@]}"; do
  lake env lean "TwinGoldFqt/$module.lean" 2>&1 | tee "$logs/$module.log"
done
root=$PWD
ln -s "$root/TwinGoldFqt" "$logs/TwinGoldFqt"
(cd "$logs" && python3 "$root/lean-audit/check_axioms.py" "${modules[@]}")
