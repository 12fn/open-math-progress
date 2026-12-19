export FC=${FC:-$HOME/lean/formal-conjectures}
export ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
export LEAN_PATH=.
for dep in "$FC"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dep"
done
export LEAN_NUM_THREADS=2
ulimit -c 0
