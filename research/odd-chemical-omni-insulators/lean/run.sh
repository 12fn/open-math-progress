set -eu
export FC=${FC:-$HOME/lean/formal-conjectures}
export LEAN_PATH=
for d in "$FC"/.lake/packages/*; do LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"; done
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" -j1 -M2700 "$@"
