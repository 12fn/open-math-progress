# The 13 + 8 additive runs of hunt.cpp whose share on the shortest path fell at some stage, followed to 3e7 steps.
# usage: followup.sh HUNT_PROGRAM cyclic|acyclic
set -euo pipefail
case "${2:-}" in
  cyclic)  runs="264 322 395 475 567 880 982 993 997 1151 1226 1251 1423"; seed=31; dmax=.7 ;;
  acyclic) runs="1186 1433 1600 1952 2182 2262 3748 3911"; seed=41; dmax=.9; export DAG=1 ;;
  *) echo "usage: followup.sh HUNT_PROGRAM cyclic|acyclic" >&2; exit 2 ;;
esac
for r in $runs; do ONLY=$r "$1" add $seed 1 3000 5 .9 6 .001 $dmax; done
