export TMPDIR="$PWD/build" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 LEAN_NUM_THREADS=1
if command -v taskset >/dev/null; then
    taskset -pc "$(python3 -c 'import os;print(",".join(map(str,sorted(os.sched_getaffinity(0))[:4])))')" $$ >/dev/null
fi
