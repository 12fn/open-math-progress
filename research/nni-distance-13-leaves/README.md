# The unrooted NNI distance on 13 leaves

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **Distance exactly 24 for the stated pair is CONFIRMED** by an independent search with no leaf merging: balls of radius 12 and 11 (365,540,865 and 155,814,373 trees) are disjoint, while radii 12 and 12 meet. The diameter upper bound and the radius 23 were not checked. Prior work was not re-audited there.


**Solved.** The labelled unrooted NNI graph on 13 leaves has **diameter 24 and radius 23**. The following pair has distance **exactly 24**. Read each expression as a binary tree, disregard sibling order and attach leaf 0 to the outermost node. All thirteen leaves have distinct labels.

**Prior work and verification (audited 20 December 2026).** We found no earlier claim for 13 leaves; known exact diameters stop at smaller sizes. An independent [Opus referee](audit-opus/AUDIT.md) **independently confirmed d(S,T) ≥ 24** by its own meet-in-the-middle search (radius-12 and radius-11 balls, 1.46·10⁸ and 1.34·10⁸ states, disjoint), checked both 24-move paths, and reproduced the known diameters for 5–11 leaves. **The upper bound (diameter ≤ 24) and the radius 23 rest on our 66-row sweep over 6.2·10¹⁰ slots**, whose checker the referee read line by line but did not re-run in full. Unpublished.

```text
S = ((((((1,2),3),4),5),6),(((((7,8),9),10),11),12))
T = (((((6,(7,2)),11),4),(((12,(8,1)),5),10)),(9,3))
```

[Proof and algorithm](proof.md) · [24-move path](cert/diameter.path) · [Forward certificate](cert/66.txt) · [Independent reverse instance](cert/reverse.txt)

There are **two** diametral pairs up to simultaneous relabelling and endpoint exchange. The [second witness](cert/second.path) has two endpoints of the same shape. The two orbits together contain 6,227,020,800 unordered labelled pairs. The [classification check](checks/classification.log) records the counts. Of the 66 unlabelled source shapes, 63 have eccentricity 23 and three have eccentricity 24.

## Exact question

Shortlist item 6 (unpublished note) says “Seek **one pair at distance at least 23**, preferably 24.” This is the threshold being settled.

The cited source is Fack, Lievens and Van der Jeugt, [*On the diameter of the rotation graph of binary coupling trees*](https://doi.org/10.1016/S0012-365X%2801%2900418-6), Discrete Mathematics 245 (2002), 1–18. I read the [Ghent manuscript](https://backoffice.biblio.ugent.be/download/324026/1127477). It asks in §1, “The question is then to determine the diameter of this graph.” In §3, “The diameter of $G_n$ for $n \le 10$ is shown in Table 2.” The paper itself gives no 23 conjecture. The requested case is $G_{11}$, using 11 internal nodes and 13 leaves in the extended convention. The source link for this item is a journal manuscript. I found no corresponding arXiv ID.

## Trust and scope

This is a computer-assisted proof. The global upper bound uses 66 distance arrays with a total of 62,435,280,600 entries. Every array passed a standalone local checker. A separate program generated every skeleton up to isomorphism and verified coverage. From $S$, an untrusted BFS on 3,774,320,550 coloured states produced an array checked independently by resolving every ternary node in every context. The checker confirmed that distances change by at most one on every edge and every positive distance has a neighbour one lower. From $T$, an independent computation using different colours and repeated whole-graph triangle passes on 1,979,000,100 states confirmed the same distance. Each computation places the other endpoint alone in its final **coloured** layer. Both distinguish actual trees by exact ranks. Neither uses probabilistic hashing.

Lean 4.33.1 verifies both 24-move paths, their leaf labels, the equivalence of reachability under both forward colourings, and the conditional distance-certificate theorems. See [faithfulness.md](lean/faithfulness.md). The array and shape checks are external. The proof relies on the stated algorithms, checker implementations, compiler and hardware. No kernel verification of billions of entries is claimed.

I found no earlier solution of this finite case in the [prior-work check](PRIOR.md). That search has gaps. There is no claim of a general diameter formula.

## Reproduction

Run from this directory on 64-bit Linux with Python 3.10+, a C++17 compiler supporting GCC atomics and OpenMP, `taskset` and user systemd. The `scope` wrapper invokes `systemd-run --user --scope -q -p MemoryMax=6G`, restricts affinity to at most four CPUs and uses four OpenMP threads. Run the following blocks sequentially. Paths are relative to this directory except for the requested Lean dependency.

### Standalone pair check

```sh
./scope ./build.sh
python3 check.py cert/66.txt cert/diameter.path
python3 check.py --reverse cert/reverse.txt cert/diameter.path
./scope ./verify cert/reverse.txt --pair
```

This verifies both endpoint projections and the labelled path. The last command proves the matching lower bound from the reverse endpoint using only the checker and three lines of input, without invoking the search program. Its output should end in `ACCEPT` with maximum 24.

### Reconstruct the forward certificate

```sh
./scope ./run.sh check 66
python3 lift.py tmp/work.log | cmp - cert/diameter.path
```

The compact certificate for a row consists of the source, a far vertex, the maximum and the full layer census. The large byte arrays are generated temporarily, checked and discarded. The census alone would be insufficient. To check any numbered row entirely independently of the producer, use e.g. `./scope ./verify cert/66.txt`. Alternatively, to retain the array for direct inspection, run

```sh
mkdir -p tmp
./scope ./search "$(head -n 1 cert/66.txt)" tmp/66.bin > tmp/66.log
./scope ./verify cert/66.txt tmp/66.bin
```

### Diameter and classification

```sh
python3 sources.py | cmp - sources.txt
python3 check.py cert
./scope ./run.sh check
python3 -B classify.py cert cert/orbit.txt
```

The sweep regenerates and checks every distance array. Run one copy at a time because it reuses `tmp/work.bin`. Allow about 4 GB of free space. Run one row at a time as in the forward example to recover paths using `lift.py`. Row 64 produces `second.path`, row 66 produces `diameter.path` and row 1 produces `pair.path`.

To rerun just the second extremal type without a search binary, use `./scope ./verify cert/64.txt` and `python3 check.py cert/64.txt cert/second.path`. The classification step uses the verified layer counts. Its structural checks alone do not certify those distances.

The complete checker-only alternative to the sweep is slower and does not require the producer or the source list.

```sh
for i in $(seq 1 66); do ./scope ./verify "cert/$i.txt" || exit 1; done
python3 -B classify.py cert cert/orbit.txt
```

The [initial batch](checks/initial.log) and [remaining checks](checks/sweep.log) record the full sweep. The [reverse run](checks/reverse.log) and [second witness replay](checks/standalone-64.log) are separate computations. I used the producer plus local checker for the full set. I also ran standalone reconstruction for the reverse pair, row 64 and row 1. The full checker-only alternative is provided for reproducibility.

### Mutation tests

```sh
./scope python3 mutate.py
./scope python3 mutate.py --full
```

The first command uses the smaller row 1 for array corruption. The second uses row 66. After a positive control, each requires clean rejection of a census-preserving distance swap, a false two-layer labelling passing the edge inequalities, broken paths, duplicate skeletons, a wrong quotient size and a changed pair count. [An additional 23-step example](cert/pair.path) goes with [row 1](cert/1.txt).

### Lean

```sh
(cd lean && FC=~/lean/formal-conjectures ./check.sh)
```

This compares the toolchain, regenerates the path proof for comparison, checks all three Lean files and prints the dependencies of the main theorems. Only `propext`, `Classical.choice` and `Quot.sound` occur among the reported axioms.
