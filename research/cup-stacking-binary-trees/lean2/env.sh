export FC=${FC:-$HOME/lean/formal-conjectures}
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH
export OBJ=${OBJ:-build}
export LEAN_PATH=$PWD/$OBJ:$FC/.lake/build/lib/lean
for p in "$FC"/.lake/packages/*; do export LEAN_PATH=$LEAN_PATH:$p/.lake/build/lib/lean; done
export LEAN_NUM_THREADS=2
export PYTHONDONTWRITEBYTECODE=1
taskset -pc 0-4 $$ >/dev/null
mkdir -p "$OBJ/Cup/Data"
checklean() {
 local f=$1 src=. 
 if [[ $f == Cup/* ]]; then src=../lean; fi
 echo "== $f"
 lean -j2 --root="$src" "$src/$f.lean" -o "$OBJ/$f.olean"
}
