# Source from the project directory before compiling or running.
export TMPDIR="$PWD/tmp" PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
ulimit -f 190000
ulimit -v 7150000
export OMP_NUM_THREADS=7 OMP_DYNAMIC=false
taskset -pc 0-7 $$ >/dev/null
