#!/usr/bin/env bash
# Checks ExtraLeaks.lean. FC is the folder of a Lean 4 project with a built Mathlib. Nothing is downloaded.
set -euo pipefail
FILE="$(cd "$(dirname "$0")" && pwd)/ExtraLeaks.lean"
FC="${FC:-$HOME/lean/formal-conjectures}"
cd "$FC"
lake env lean "$FILE"
