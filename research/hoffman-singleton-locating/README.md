# Locating the Hoffman–Singleton graph


**Standalone repository with a draft paper:** [12fn/hoffman-singleton-locating](https://github.com/12fn/hoffman-singleton-locating).
> **Trust.** Computer-assisted. The seven-colouring, the lower bound for at most five colours, the graph facts and the counting lemmas are kernel-checked in Lean 4; the exclusion of six colours is an exhaustive symmetry-reduced search, confirmed by an independent referee ([audit-astra](audit-astra/AUDIT.md)) with its own enumerator and per-case CaDiCaL UNSAT proofs checked by drat-trim. The cube files and DRAT proofs (about 150 MB) are not included; `audit-astra/batch.py` and the commands in the audit regenerate and check them. No human has checked the argument line by line.


G. Araujo-Pardo, N. Cordero-Michel, D. González-Moreno and C. Hernando, *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*, [arXiv:2612.25442v1, §5 item 4, p. 17](https://arxiv.org/pdf/2612.25442v1#page=17).

> 4. Find the exact value for $\chi_L(H)$ and $\chi_{NL}(H)$, where $H$ is the Hoffman-Singleton graph.

## Verdict

**Solved by a computer-assisted proof.** The exact values are
$$
\boxed{\chi_L(H)=\chi_{NL}(H)=7}.
$$
There is no locating or neighbour-locating six-colouring. The diameter is two, so the two notions coincide. With five or fewer labels, the intersecting neighbour sets in each class give the bound $5\cdot 8<50$. A checked seven-colouring attains the resulting lower bound.

**Prior work (audited 19 December 2026).**

[Araujo-Pardo, Cordero-Michel, González-Moreno and Hernando](https://arxiv.org/pdf/2612.25442v1#page=5) (15 December 2026, Proposition 4 and Table 1) proved equality of the parameters and bounds of 6 and 7, including a seven-colouring. [TrureTuring](https://github.com/the-omega-institute/trureturing/issues/45802) (19 December) reported a six-colour attempt with one collision and no impossibility certificate. Our contribution is the unrestricted exclusion of six colours, forcing both values to equal 7.

The key to excluding six was to count the colours that vertices miss. Each class must have distinct five-bit rows. Summing the minimum number of missing bits on each subset of columns rules out many class profiles. The remaining cases split by symmetry and by the first four classes. Two colours remain, so the verifier can enumerate bipartitions of the residual graph.

The [independent replay](verification.log) covered **43** first-class orbits and **529,324** second cases. It checked every surviving completion. All **216,230,939** complete orientations tested had a repeated signature. The [six negative tests](mutation.log) each rejected the corrupted certificate for the intended reason.

## Trust level and limits

This is a finite exhaustive proof with an independently written C++20 checker and a mathematical justification of the checking rules. It uses a custom case certificate with exhaustive replay. No DRAT trace is included. It requires trusting the proof rules, the checker implementation, compiler and hardware. The checker reconstructs all subproblems and tests them directly. Both programs were written during this investigation. There has been no external peer review.

**Lean coverage is partial.** The kernel verifies the graph properties, equivalence, bounds of 6 and 7, the seven-colouring, symmetry generators, relabelling, and counting lemmas. It proves that the two equalities to 7 are equivalent to six-colour nonexistence. The large case replay is outside Lean. The printed dependencies use only `propext`, `Classical.choice` and `Quot.sound`.

## What to check

* [proof.md](proof.md) proves the reductions, pruning inequalities and coverage under symmetry. It describes the SAT instance, certificate format and verifier.
* [seven.txt](seven.txt) encodes the authors' [Table 1](https://arxiv.org/pdf/2612.25442v1#page=6). [check.py](check.py) checks the graph, complementary-pair counts, edge constraints, neighbourhood sets and distance vectors using only Python's standard library.
* [certificate/](certificate/) is a problem-specific UNSAT certificate by cases. [verify.cpp](verify.cpp) is a standalone checker, written separately from [the generator](search/exact.cpp). It checks the permutations, reconstructs the profile tree and all required first and second cases, and expands the prescribed subproblems itself. Every completion must have a collision. Each second-case record also gives five counts that must match. No external SAT solver or DRAT parser is needed.
* [mutation.py](mutation.py) checks for the expected rejection reasons. It changes a colour to create an improper edge, changes a colour while preserving properness to induce a signature collision, corrupts a permutation, drops a first orbit, drops a second case, and alters a nonzero completion tally. All changes use temporary copies.
* [lean/faithfulness.md](lean/faithfulness.md) specifies which parts are machine-checked in Lean 4.33.1 with Mathlib. [NOTES.md](NOTES.md) records the investigation.

## Reproduction

From this directory with Python 3, GNU C++ with OpenMP, and the indicated prebuilt Lean environment, run

```bash
FC=~/lean/formal-conjectures ./run_checks.sh
```

The individual checks can also be run as follows. The C++ verifier has no Lean dependency.

```bash
export TMPDIR="$PWD" OMP_NUM_THREADS=4 OMP_THREAD_LIMIT=4
ulimit -v 11000000
python3 check.py
g++ -std=c++20 -O3 -march=native -Wall -Wextra -fopenmp verify.cpp -o verify
python3 mutation.py
FC=~/lean/formal-conjectures ./lean/run.sh
./verify
```

Only a full replay with exit code 0 and the last line `VERIFIED UNSAT for six colours` establishes exclusion. For a quick partial replay, `./verify certificate 7` checks all first-orbit coverage and then just case 07. The four-thread check prints cases in completion order. On this aarch64 host with GCC 13.3 the full C++ replay took 11 min 34 s and peaked at about 548 MiB resident memory. The logs are [seven colours](check.log), [mutations](mutation.log), [Lean](lean/check.log) and [full replay](verification.log).

To check agreement of the saved transcripts with each other and with the certificate counts, run `python3 compare_logs.py`. This consistency check alone cannot prove exclusion.

For optional regeneration, `./search/regenerate.sh` writes a fresh subdirectory under this directory and compares the generated files with the supplied certificate. The proof uses only the standalone checkers. The original [search log](search/full.log) has one line per case with the index, first type, second-case count, five branch counts and two timing fields. The stochastic search and the scout's probes play no role in the proof.

## Prior work

The [dated search record](PRIOR.md) found no later arXiv version or earlier resolution of this item. This is a limited search of public sources, with possible indexing lag.
