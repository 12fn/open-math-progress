# Discovery code (outside the proof)

The proof only needs the files in `data/`, `cert/`, the independent checkers and, for the formal result, `lean/`. All commands here start at the project root. The discovery code was run on AArch64 Linux with GCC 13.3 and Python 3.12. Use `-march=native` in place of `-mcpu=native` on x86. Floating-point paths, tie breaking and therefore discovery results can change across builds. A compiler or LP failure in this directory cannot validate a certificate.

## Finding the schedule

`prepare.py` makes one row per unordered pair, sorted lexicographically, with the two team IDs, the published slot and the 25 cheaper orientation prices. A file such as `x2` contains one selected round per such row. The original seeds came from changing small groups of complete rounds with bounded DFS (`rounds.cpp`) and changing games incident to selected teams or in selected rounds with cost shifts and a node budget (`lns.cpp`). The following optional commands reconstruct that part of the search.

```sh
mkdir -p .tmp
export TMPDIR=$PWD/.tmp
g++ -O3 -mcpu=native search/rounds.cpp -o .tmp/rounds
g++ -O3 -mcpu=native search/lns.cpp -o .tmp/lns
.tmp/rounds 3 .tmp/r
.tmp/lns 10 .tmp/l search/x1
```

The walk can leave feasibility. View each scheduled game as covering its pair and its two team-round positions. At each step choose an uncovered position, sample a triple containing it and evict any overlapping triples. Candidate probabilities depend on a temperature, the net change in approximate reduced costs from `simple.frac`, and a penalty for increasing the number of vacant positions. A full cover allows a score update and another perturbation. `walk.cpp` is the two initial runs combined, stopping after the blocks that produced the saved intermediate solutions `x6` and `x7`. In `elite.cpp`, sometimes sample two vacancies, and cache low reduced-cost states at each number of missing games for restarts. A large diagnostic sentinel in the logs denotes a missing state. Only full covers contribute candidates. `export.py` chooses cheaper venues and emits directed XML.

To replay from the saved intermediate `x2` through the successful restart, run

```sh
bash search/replay.sh
```

The script compares the exported XML byte for byte with the final certificate. Replaying discovery is optional. It is not part of the verification.

## Finding prices and certificates

`dual.cpp` uses a primal-dual predictor-corrector method to estimate LP solutions. `separate.py` looks for violated inequalities on odd subsets of the teams in a round. The files `simple.frac` and `lp.frac` hold approximate primal values and reduced costs before and after adding cuts. Each line corresponds to one pair and round with the round varying fastest. The following regenerates those estimates into scratch files, keeping the original search inputs intact.

```sh
mkdir -p .tmp
export TMPDIR=$PWD/.tmp
python3 search/prepare.py > .tmp/input
cmp .tmp/input search/input
g++ -O3 -mcpu=native search/dual.cpp -o .tmp/dual
.tmp/dual .tmp/simple
python3 search/separate.py .tmp/simple > .tmp/c1
for i in 1 2 3 4; do
  .tmp/dual .tmp/lp .tmp/c$i
  python3 search/separate.py .tmp/lp .tmp/c$i > .tmp/c$((i+1))
done
```

The saved dual in `cert/lower.txt` provides starting prices and the list of tagged odd sets for `prove.cpp`. That program searches for a binary proof tree. It estimates useful branches from fractional values and tries both sides of several candidates. It uses acceleration and a quadratic smoothing of the minimum reduced cost over allowed rounds per pair. It can restrict the working set during price updates. Candidate leaves are priced over the full remaining domains, with a margin for integer conversion. Both final auditors recompute these domains and the whole bound. They never read the search's numerical estimates or any branch log.

To repeat the large run with two single-threaded worker processes, use the following. `batch.py` splits at the first four binary decisions, checks the prefixes match during assembly and rejoins the subtrees. Allow space for scratch text files in `.tmp/`.

```sh
mkdir -p .tmp
export TMPDIR=$PWD/.tmp
g++ -O3 -mcpu=native -ffast-math search/prove.cpp -o .tmp/prove
python3 search/batch.py 10850 2
python3 check_tree.py --target 10850 --tree .tmp/proof10850
```

For the earlier targets, the single-worker invocations were `.tmp/prove 10725 .tmp/tree 820 5` and `.tmp/prove 10800 .tmp/tree800 780 6`. Check either output with the same Python command and the corresponding arguments. The distributed final proof was compressed with `xz --threads=1 -6 -c .tmp/proof10850`.
