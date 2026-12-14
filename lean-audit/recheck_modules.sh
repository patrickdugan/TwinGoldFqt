#!/usr/bin/env bash
# Run from the checkout after lake build. Keep independent Lean processes
# and logs for every module, then emit the reports in the inventory order.
set -euo pipefail
export logs=${1:?Specify the log directory}
shift
python3 lean-audit/check_coverage.py "$@"
printf '%s\n' "$@" | lake env xargs -P 2 -n 1 bash -c '
  lean "TwinGoldFqt/$1.lean" > "$logs/$1.log" 2>&1 || {
    cat "$logs/$1.log"
    exit 1
  }
' _
for module in "$@"; do
  cat "$logs/$module.log"
  if grep -E 'sorryAx|declaration uses .sorry.' "$logs/$module.log"; then
    exit 1
  fi
done
root=$PWD
ln -s "$root/TwinGoldFqt" "$logs/TwinGoldFqt"
(cd "$logs" && python3 "$root/lean-audit/check_axioms.py" "$@")
