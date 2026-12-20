#!/usr/bin/env bash
# Use the already installed toolchain directly. No lake, elan, network or project edits.
set -eu
cd "$(dirname "$0")"
export TMPDIR=$PWD
export LEAN_PATH=$PWD/build
mkdir -p "$LEAN_PATH"
lean_bin=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"}
"$lean_bin" --version
for unit in RadioBase Radio6Parts RadioPath K3Cert
do
  f="$PWD/../lean/$unit.lean"
  sha256sum "$f"
  /usr/bin/time -f 'exit %x, seconds %e, peak RSS %M KiB' "$lean_bin" -j2 -M6000 --root="$PWD/../lean" -o "$LEAN_PATH/$unit.olean" "$f"
done
