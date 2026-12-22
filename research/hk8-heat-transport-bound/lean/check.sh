#!/bin/sh
# usage: FC=<checkout with Lean 4.33.1 + Mathlib built> sh check.sh
here=$(cd "$(dirname "$0")" && pwd)
cd "${FC:-$HOME/lean/formal-conjectures}" && lake env lean "$here/HK8.lean"
