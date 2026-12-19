# Discovery programs

Run from the project root. These commands only regenerate candidates in `work/`. The proof and the independent verification commands in README.md use the shipped files under `certs/`. Floating point and randomness occur only in discovery. The results of discovery can depend on the compiler, processor and standard library.

```sh
mkdir -p work
export TMPDIR=$PWD/work
python3 search/generate.py 17 18 19 20
for p in find search propose; do
    g++ -O3 -std=c++17 -mcpu=native search/$p.cpp -o work/$p
done
```

These build commands target the AArch64 Linux environment of the run. On x86 use `-march=native` in place of `-mcpu=native`. The search programs use the GNU C++ library.

## Lower witnesses

```sh
for n in 17 18; do
    work/find simple 100 <work/$n.in >work/$n.txt
done
work/find warm 4000 <work/19.in >work/19.txt
work/find islands 44000 <work/20.in >work/20.txt
```

`find.cpp` scores a set by ten times its size minus twelve times its number of contained minimal forbidden supports. Bit flips follow a cooling schedule. Finally it removes conflicting elements and adds unblocked ones. The warm search perturbs a consecutive region of a good set, sometimes mixing two sets first. The islands search restarts the population periodically. In hints mode it works downwards through prefixes to find candidates for jumps.

## Upper profiles

```sh
for n in 17 18 19; do
    work/search work/$n.ub work/$n.subset <work/$n.in
done
```

These commands search for the maximum at each prefix. Only upper inequalities and the final optimum are certified. For 19 the exploratory run used annealed candidates for some feasible steps. To use such a speedup, add two arguments to the search command, an empty file and a hint file prepared by the following command.

```sh
work/find hints 2500 200 work/19.txt <work/19.in >work/19.hints
```

For 20, stop this search at 165 positions. The search can resume from a prefix file, so the same method works on the original input or on an instance truncated at that position. The following commands use the truncated instance. The warm search supplies the earlier 159-element seed used in this experiment.

```sh
work/find warm 2000 <work/20.in >work/seed20.txt
work/find hints 2400 155 work/seed20.txt <work/20.in >work/20.hints
python3 search/prefix.py 165 <work/20.in >work/early.in
work/search work/early.ub work/early.txt /dev/null work/20.hints <work/early.in
work/propose work/early.ub work/20.hints 5e9 <work/20.in >work/20.ub
```

`propose.cpp` starts with the initial profile and uses sizes from the hint log for the rest. It can move jumps earlier based on rough estimates of subtree sizes. It estimates by sampling levels of a tree, even ignoring some long-range constraints. This helps allocate work between prefix tests. **Only a candidate is produced.** A complete, untruncated, exact replay is essential. The final upper bounds never rely on the estimates, the hint log, or optimality of any individual prefix.
