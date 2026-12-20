#!/usr/bin/env bash
# Run certifying checks sequentially. Optional arguments add C++ streams
# and the submitter's own tests. The independent search need not be rerun.
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
ulimit -v 8500000
(cd ..; sha256sum --check --quiet audit-astra/SOURCES.sha256)
python3 -B margins.py
python3 -B finite.py
python3 -B palettes.py
python3 -B resolve.py
python3 -B coefficients.py
python3 -B -u recheck.py
for opt in "$@"; do
    case "$opt" in
       --streams) bash streams.sh ;;
       --submitted) (cd ..; python3 -B -u test.py --wide; python3 -B bookcheck.py)
                    python3 -B rerun_stream.py --wide ;;
       *) echo "Unknown argument $opt" >&2; exit 2 ;;
    esac
done
