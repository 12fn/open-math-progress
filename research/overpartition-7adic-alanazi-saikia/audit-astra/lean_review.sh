#!/usr/bin/env bash
# Optional local re-elaboration of the submitted Lean statements. No downloads.
set -euo pipefail
cd "$(dirname "$0")"
source_dir="$(realpath ../lean)"
tool="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}"
lib="${FC:-$HOME/lean/formal-conjectures}/.lake/packages"
scratch=$(mktemp -d "$PWD/lean-review.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
ulimit -v 9000000
ulimit -c 0
export MALLOC_ARENA_MAX=1
export HOME="$scratch" TMPDIR="$scratch" XDG_CACHE_HOME="$scratch"
export LEAN_PATH="$scratch:$(printf '%s:' "$lib"/*/.lake/build/lib/lean)"
cd "$scratch"
"$tool" --version
for module in Tower Bounds Witness; do
    echo "$module"
    "$tool" -j1 -M4500 -DElab.async=false --root="$source_dir" -o "$scratch/$module.olean" "$source_dir/$module.lean"
done
