#!/usr/bin/env bash
# Run in formal/ after lake build, using Lean 4.36.0.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
if grep -E '(warning|error).*(FiniteSteps|Erdos910)[A-Za-z/]*\.lean:[0-9]+' logs/build.txt; then
  echo "The build reported a warning or an error in a project file."
  exit 1
fi
python3 -B -u ci/axioms.py 2>&1 | tee logs/axioms.txt
# Replay each module's own declarations in the kernel. Mathlib is imported in
# full and is loaded from its cache, so it is not replayed.
for name in FiniteSteps Erdos910.Connectivity Erdos910.Counting Erdos910.Transport \
    Erdos910.Forest Erdos910.Tests Erdos910.Bookkeeping Erdos910.Dimension; do
  leanchecker -v "$name" 2>&1 | tee "logs/kernel-$name.txt"
  grep -Fxq "replaying $name" "logs/kernel-$name.txt"
done
echo "Kernel replay completed for the declarations of all eight proof modules."
