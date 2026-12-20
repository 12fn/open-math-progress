#!/bin/bash
# Start in the project directory. Run within the resource scope in RESULT.md.
set -eu -o pipefail
bash lean/run.sh --version
python3 lean/translate.py | cmp - lean/Result.lean
for name in Basic Caps Prices Packing Upper Jobs Tests; do
    bash lean/run.sh -o "lean/$name.olean" "lean/$name.lean"
done
bash lean/run.sh lean/Result.lean
