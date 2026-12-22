#!/bin/bash
# The search of the third referee, and the further computation in section 4 of
# ../extension.md. Works in a temporary folder and writes nothing here.
#
#   bash run.sh             the two theorems again, with search.cpp
#   FURTHER=1 bash run.sh   also the cutoffs 0.08935 and 0.087, with search.cpp
#                           and with ../extension/enumerate.cpp
#
# Needs g++ and python3. The proof of the inequalities needs python-flint, and the
# geometry of the two further tables also numpy, sympy and regina. PYTHON names the
# interpreter that has them. Counts may differ from machine to machine.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
PYTHON="${PYTHON:-python3}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
skipped=""
has() { "$PYTHON" -c "import $1" >/dev/null 2>&1; }

g++ ${CXXFLAGS:--O2} -std=c++17 search.cpp -o "$work/search"
search() {  # class cutoff guard
  echo "== search.cpp, class $1, cutoff $2, at most $3 tetrahedra"
  "$work/search" "$1" "$2" 1 "$3" "$work/ineq-$1-$2" > "$work/search-$1-$2" 2>/dev/null
  grep -o 'distinct [0-9]*\|maxn [0-9]*\|GUARD HITS [0-9]*\|^distinct inequalities.*' "$work/search-$1-$2" | paste -sd' '
  python3 -B further.py tables "$work/search-$1-$2"
  if has flint; then
    (cd "$work" && "$PYTHON" -B "$OLDPWD/leafballs.py" "ineq-$1-$2:$2")
  else
    skipped=" inequalities(flint)"
  fi
}
search o 0.0893 40
search n 0.0869 40

if [ "${FURTHER:-0}" = 1 ]; then
  search o 0.08935 47
  search n 0.087 47
  g++ ${CXXFLAGS:--O2} -std=c++17 ../extension/enumerate.cpp -o "$work/enumerate"
  for spec in "0.08935 o" "0.087 n"; do
    read -r cutoff class <<<"$spec"
    echo "== enumerate.cpp, class $class, cutoff $cutoff, at most 60 tetrahedra, two orders"
    for order in 1 2; do
      "$work/enumerate" "$cutoff" "$class" strip "$work/cert-$cutoff-$order" 60 "$order" > "$work/enumerate-$class-$cutoff-$order" 2>&1
      grep -E '^(nodes|maxn)' "$work/enumerate-$class-$cutoff-$order" | paste -sd' '
    done
    python3 -B further.py tables "$work/search-$class-$cutoff" "$work"/enumerate-$class-$cutoff-{1,2}
    if has flint; then
      (cd "$work" && "$PYTHON" -B "$OLDPWD/../extension/leafcheck.py" cert-$cutoff-{1,2}:$cutoff)
    fi
  done
  if has "flint, numpy, sympy, regina"; then
    echo "== The two further tables with 20 tetrahedra"
    "$PYTHON" -B further.py geometry "$work/search-o-0.08935"
  else
    skipped="$skipped geometry(flint,numpy,sympy,regina)"
  fi
fi
if [ -n "$skipped" ]; then echo "Skipped, with what is needed:$skipped"; fi
echo "ALL CHECKS THAT WERE RUN PASSED"
