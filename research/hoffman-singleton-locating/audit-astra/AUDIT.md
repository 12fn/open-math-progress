# Referee audit of the Hoffman–Singleton colouring claim

**Verdict — SOUND.** The locating and neighbour-locating chromatic numbers of the Hoffman–Singleton graph both equal **7**. The supplied seven-colouring passes both tests. The intersection argument excludes palettes of five or fewer colours. My independent case split for six colours left 1,626,215 cases. CaDiCaL proved **all 1,605 batches UNSAT**, and drat-trim verified every binary DRAT proof with zero warnings. Thus no six-colouring can be locating. The submitted certificate also passed a full fresh replay.

The [batch summary](summary.log), [checker transcript](checker.log), [proof archive](proofs/) and [fresh supplied-verifier output](supplied/run.log) are local to this audit. The proof of case coverage below is necessary to the verdict.

The question is [Araujo-Pardo et al., arXiv:2612.25442v1, §5 item 4](https://arxiv.org/pdf/2612.25442v1#page=17). I checked the definitions on p. 2, the graph on p. 5, Table 1 and Proposition 4 on p. 6, and the question on p. 17. I did no priority search. The audited inputs are fingerprinted in [inputs.sha256](inputs.sha256).

## Graph, witness, and small palettes

[graph.py](graph.py) generates two banks of five 5-cycles. My vertex $10j+2i+t$ denotes point $(i,j)$ for $t=0$ or line $[i,2j]$ for $t=1$, with all coordinates modulo 5. In each bank advance $j$ by one. Match line vertex $(i,j,1)$ to point vertex $(x,2j+ix,0)$ in every cycle $x$. This is the construction in §3 after reindexing. [replay.py](replay.py) separately evaluates the paper's pair predicate and checks equality with the [175 generated edges](graph.txt).

I obtained a simple graph of order 50 and degree 7. Floyd–Warshall gave diameter 2. Adjacent pairs have zero common neighbours and distinct nonadjacent pairs have exactly one. These tests exclude triangles and 4-cycles, and $0,10,20,30,40,0$ is a 5-cycle in my numbering.

I mapped [seven.txt](../seven.txt) according to $5i+j$ and $25+5i+(2j\bmod 5)$, respectively. The labels agree with Table 1 after subtracting one. All edges are proper. The seven class sizes are **9, 8, 6, 6, 6, 8, 7**. I computed distances to classes by minima over the distance matrix, and separately computed sets of colours on open neighbourhoods. There are **50 distinct distance vectors** and **50 distinct pairs of own colour and neighbourhood set**. [graph.log](graph.log) gives both per vertex.

For any proper surjection, distance to a class is 0 for one's own class, 1 for a colour seen on a neighbour and 2 otherwise. The last case uses nonemptiness and diameter 2. The two codes determine each other, so the two chromatic numbers coincide.

With at most five colours, pad the label set to five solely for the set count. Vertices of one colour are pairwise nonadjacent, so every two have a common neighbour. Their neighbourhood colour sets must therefore intersect, and location requires them to be distinct. Properness puts these sets on the four other labels. The 16 subsets form eight disjoint pairs under complementation. At most one member of each pair is possible, so $50\le5\cdot 8=40$ would follow. Padding never requires taking distances to an empty class.

## Direct SAT formulation

[direct.py](direct.py) requires exactly one true atom $X_{vi}$ per vertex by a positive clause and pairwise exclusions. Each label must occur. For each vertex and label it encodes
$$
 Y_{vi}\ \longleftrightarrow\ \bigvee_{w\in N(v)}X_{wi},
 \qquad \neg X_{vi}\lor\neg Y_{vi}.
$$
The second clause enforces properness. For each unordered nonedge $u,v$ and each label $j$ a witness $D_j$ local to the pair implies both $Y_{uj}\lor Y_{vj}$ and $\neg Y_{uj}\lor\neg Y_{vj}$. For every $i$ add
$$
 \neg X_{ui}\lor\neg X_{vi}\lor D_0\lor\cdots\lor D_5.
$$
An asserted witness forces a differing bit. Given a valid colouring one can assert exactly the differing bits. This explains why the one-way implications suffice, why the own bit is harmless, and why adjacent pairs need no witnesses.

The [unsplit instance](full.cnf) orders labels by first occurrence. A vertex assigned $i>0$ must have an earlier vertex of colour $i-1$. Every surjection can be renamed to satisfy this. It has 6,900 variables and 22,656 clauses. The [90-second trial](full.log) stopped after 2,320,267 conflicts with UNKNOWN. It contributes no exclusion evidence. Pinning the seven-colour witness with precedence disabled gave [SAT](seven.log).

## Independent cover for the six-colour SAT runs

The split uses the mathematical idea of counting missing colours from the submission. I wrote a new enumerator using the reindexed graph, different ordering, weighted tests and residual degree bounds. It reads only [graph.txt](graph.txt). The enumeration uses no supplied generators, orbits, profiles, branch tallies, search code or certificate files. It stops with **four** classes specified. CaDiCaL must still decide all remaining colour choices, properness and separation in the original direct formula. Even residual bipartiteness is left to SAT.

### Class enumeration and necessary weighted tests

For a class $C$ write $M(C)=V\setminus(C\cup N(C))$ and call $(n,m)=(|C|,|M(C)|)$ its type. In [catalog.hpp](catalog.hpp) start with the whole graph undominated. Append a larger undominated vertex and remove its closed neighbourhood from the undominated set. Record every nonempty prefix. Every nonempty independent set has exactly its increasing sequence, and the undominated set is exactly $M(C)$. The run found 14,134,825 sets of 65 types and checked $1\le n\le15$.

In class $a$ the five missing bits on labels other than $a$ are distinct across vertices. At most one row has weight zero and at most five have weight one. Hence at least $2n_a-7$ misses are necessary, even when that lower bound is negative. Summing gives at least 58. More generally, for any nonnegative weights $w_i$,
$$
 \sum_i w_i m_i\ \ge\ \sum_a \text{sum of the }n_a\text{ least entries of }
 \left(\ \sum_{j\in S}w_j\ \right)_{S\subseteq\{0,\ldots,5\}\setminus\{a\}} .
$$
This counts weighted misses by column and bounds them by rows. Equal prices retain their multiplicities. [profiles.hpp](profiles.hpp) tries non-increasing sizes, with increasing or equal type IDs for equal sizes, allowing repetitions. It restricts the remaining size sum only by the number of slots and the largest allowed size. It uses the 58 bound and all $3^6-2^6=665$ vectors in $\{0,1,2\}^6$ containing a 1. It retains **107,639 multisets**.

As a cross-check, [crosscheck.cpp](crosscheck.cpp) rechecks independence, type, missing mask and uniqueness of every catalogue entry and compares its size with a deletion recurrence including the empty set. It separately enumerates multisets in ID order and computes the least prices by maximizing the threshold expression over integer thresholds 0 through 10. The [results](crosscheck.log) reproduce the submission's count of 158,987 with binary weights and the exact list of 107,639 with ternary weights.

Types are ordered by a fixed ID obtained by stable sorting on catalogue frequency divided by $1.85^n$. This heuristic only chooses a label order. Any fixed order suffices. For each first-four type sequence the tree stores the maximum possible $m_4+m_5$ over retained extensions. For each possible fourth type, adding its $m_3$ gives the corresponding maximum after three choices.

### Symmetries and disjointness

[permutations.hpp](permutations.hpp) maps root 0 to each target and its seven neighbours to the target's neighbours in each order. The distance-two vertices form seven branches of six children by uniqueness of common neighbours. A child and another branch's parent are nonadjacent and have a unique common neighbour in that branch. These matchings propagate a trial image of one child. The program checks **each** accepted map for bijectivity and equality of all 50 mapped neighbourhoods, with assertions enabled. It found 252,000 maps. Completeness, closure and any claim of vertex transitivity are unnecessary.

If a solution exists, choose the lexicographically least tuple of class masks among all solutions sorted by type ID, allowing all equal-type orders. A mask gives vertex $v$ weight $2^v$. Automorphisms preserve types. In [split.cpp](split.cpp) a first mask skipped as covered is an image of a strictly smaller processed one. Applying the inverse would decrease the first entry. The vertex-symmetry test skips a second mask only when a verified map fixing the first setwise decreases the second. That too contradicts minimality. Consecutive tied types have increasing masks, since an exchange would otherwise improve the tuple. These arguments apply simultaneously to the same least solution.

The loops visit every retained type prefix. They filter disjointness first against the first class, then against the second and third using blocks of at most 64 candidates. Each vertex's compatibility word starts with all valid bits and clears exactly those candidates containing it. AND over a forbidden set gives precisely the disjoint candidates. A cached fourth list is local to one fixed pair.

### Degree bounds used before SAT

After three or four choices let $q$ be the number of labels remaining (3 or 2) and let $R$ be the uncoloured vertices. A vertex is live when it has a neighbour in $R$. Partition each fixed class and $R$ separately by the chosen missing bits. Within a cell the known incident bits agree, since membership in the fixed classes agrees. The remaining label set seen, together with own colour, must distinguish all members.

In one cell let $z$ count vertices with zero neighbours in $R$, $p$ those with positive degree into $R$, $t$ those with degree one, and $h$ indicate that some degree is at least three. The code computes the three degree thresholds by merging disjoint blocks of source vertices. For instance the threshold three holds on either prior threshold three or on a $2+1$ or $1+2$ split. The following are necessary capacities and lower bounds for **remaining missing bits**, excluding one's own label.

| $q$ | Group | Necessary capacities | Lower bound |
|---|---|---|---|
| 3 | Fixed | $z\le1,\ p\le6+h,\ t\le3$ | $3z+p-h+\max(t,p-h-3)$ |
| 3 | $R$ | $z\le3,\ p\le9,\ t\le6$ | $2z+\max(t,p-3)$ |
| 2 | Fixed | $z\le1,\ p\le3,\ t\le2$ | $2z+\max(t,p-1)$ |
| 2 | $R$ | $z\le2,\ p\le2$ | $z$ |

For a fixed colour there is one empty set. With three labels, there are three singletons, three pairs and at most $h$ usable triples. At least $p-h$ live vertices miss a label, and at least $t$ and at least $p-h-3$ are singletons missing another. With two labels only one live vertex can see both. In $R$ with three labels, each own label allows an empty set, two singletons and one pair. With two labels, for each own label the only possibilities are empty and the other singleton. This proves all four bounds. [slots.py](slots.py) also independently enumerates subsets of available signatures with all compatible capped degrees, checking these and the original local bounds on [1,068 feasible histograms](slots.log).

Summing over cells gives a lower bound. The code discards a prefix only on capacity failure or when this sum exceeds the corresponding maximum over its retained type extensions. The failure sentinel 1000 exceeds even $3\cdot50$. Thus the least solution must survive every step.

### Sending the cover to SAT

[split.log](split.log) records 25 possible initial types and 34 first representatives, followed by these totals.

| Step | Count |
|---|---:|
| Pairs | 358,988 |
| Triples considered | 3,710,407,134 |
| Triples passing | 166,939,593 |
| Fourth choices considered | 69,075,466,851 |
| Four-class cases for SAT | 1,626,215 |

Each line of [cubes/](cubes/) is four decimal masks. [batch.py](batch.py) uses the **unordered** direct CNF, removing first-occurrence precedence. One positive disjunction requires some selector in the batch. Each selector implies 50 assignments, one per vertex, either its fixed colour or an auxiliary atom forcing a choice of 4 or 5 and excluding 0 through 3. It also forces the least remaining vertex to colour 4. Exchanging the last two colours preserves the first four and the full constraints. No order or type restrictions on those final two labels occur in SAT, so this exchange is always available. All other selectors can be false. A batch is satisfiable exactly when at least one of its cases extends. For $b$ cases its header has $6950+b$ variables and $22657+51b$ clauses.

## Review of the submitted argument

I read [proof.md](../proof.md), [check.py](../check.py) and [verify.cpp](../verify.cpp). The following are the points at which an incorrect rejection could have changed the answer.

* **Projection and profiles.** Equation (1) is the weighted inequality above with weights in $\{0,1\}$. The $2^{5-j}$ multiplicity is essential and is present. The threshold identity holds also for ties because all prices strictly below the cutoff are discounted and the rest of the selected entries equal the cutoff. The catalogue order is by size then miss count, so the size-based break in the multiset recursion is safe. Repeated types are allowed. The rank fits in 64 bits even using the whole catalogue size as a frequency bound. The low $64n+m$ part is below 4096 and separates distinct types on a tie. The maximum suffix budget is a valid upper bound, including when conditioning on the fourth type.
* **Orbits.** The supplied checker validates the generators and uses complete permutation keys. Closure in a finite permutation monoid supplies inverses. Coverage is checked by images of the first sets. Once the first class is fixed, the second class can be minimized jointly over its tied candidates and the first stabilizer. After the minimizing move no remaining tied candidate can be smaller, by the same minimization. Sorting the rest therefore permits the second-to-third and third-to-fourth comparisons. There is no required first-to-second comparison in their certificate.
* **Three fixed classes.** The own bit is excluded. With fixed colour the seven live costs are $0,1,1,1,2,2,2$, giving the cumulative costs $0,0,1,2,3,5,7,9$ for zero through seven vertices. The unique non-live slot costs 3. In the residual group there are three choices of own colour, each with costs $0,1,1$ when live and 2 otherwise. These give exactly the stated capacities and charges. The neighbourhood union tests liveness even for vertices still unassigned. Relaxing dependencies between cells can only weaken a rejection test.
* **Four fixed classes.** The local bounds are three live and one non-live per fixed class, and two of each in the residual group. The blank-pattern bound of 20 follows by addition. Ignoring single-vertex cells is safe. The bit indexes filter the intended disjoint sets and the fourth-class cache is reset per pair.
* **Completion.** The two remaining classes must bipartition the induced residual graph. The frontier check rejects a same-side edge. Every connected component, including a singleton, has its two orientations. Fixing the first gives one representative under simultaneous exchange, since the verifier imposes no final type order. Skipping an empty class is valid. The final test computes incident-colour sets, uses a 64-bit mask for the 64 possible words separately in each own class, and requires a collision at every tested leaf. No counting assumption substitutes for this check.

I found no unsound reduction or missing branch. [supplied.sh](supplied.sh) builds their verifier in this directory and runs their checks with temporary data here. The [witness output](supplied/witness.log) and [six rejection tests](supplied/mutations.log) reproduced their logs byte for byte. The [saved transcripts and case files](supplied/consistency.log) also agreed. The [fresh complete execution](supplied/run.log) returned 0, ended in `VERIFIED UNSAT for six colours`, and matched [verification.log](../verification.log) after sorting to account for thread order. It reproduced all 43 first cases, 529,324 second cases and 216,230,939 complete orientations with zero accepted colourings. The independent split uses different cases, so its intermediate totals need not match these.

## SAT proof evidence

[certify.py](certify.py) groups consecutive lines **within** each job into blocks of up to 1,024. Job IDs start at zero. A tag uses a two-digit job and a seven-digit zero-based starting line. [batches.tsv](batches.tsv) lists half-open ranges, elapsed seconds and SHA-256 digests. [checker.log](checker.log) gives the exact commands, statuses, solver and checker output and elapsed wall times for every batch. [proofs/](proofs/) holds the original binary DRAT bytes compressed with XZ and one JSON record per batch. CNFs are reproducible and their hashes are recorded. [summary.py](summary.py) checks the partition against the split totals and all four solver runs.

The following is one complete example, job 32 with 34 cases. The first command regenerates the transient input. The solver returns 20 on UNSAT and the checker returns 0 on success.

~~~sh
python3 batch.py cubes/32.txt 0 34 > proofs/32-0000000.cnf
./cadical --plain --no-lucky --no-walk -q proofs/32-0000000.cnf proofs/32-0000000.drat
./drat-trim proofs/32-0000000.cnf proofs/32-0000000.drat -i -U
~~~

~~~text
s UNSATISFIABLE
c turning on binary mode checking
c parsing input formula with 6984 variables and 24391 clauses
c finished parsing, read 13072 bytes from proof file
c detected empty clause; start verification via backward checking
c 2768 of 24391 clauses in core
c 79 of 3173 lemmas in core using 7339 resolution steps
c 0 RAT lemmas in core; 24 redundant literals in core lemmas
s VERIFIED
c verification time: 0.048 seconds
~~~

For that job the subprocesses took 0.0113 and 0.0552 seconds including startup. In [two controls](controls.log) on this batch, the checker rejected an empty proof with exit 1. Removing only the 6,300 separation clauses gave a proper six-colouring extending a case, with just 40 distinct signatures.

[replay.py](replay.py) imports none of the original CNF generator or graph modules. It reconstructs every batch independently from the pair predicate and four masks, compares byte hashes of the CNF, case lines and decompressed DRAT, and runs the same independent proof checker in forward mode with RUP only. Both passes use drat-trim, in opposite checking directions. The forward runs verified [221 batches](replay1.log), [698 batches](replay2.log) and [686 batches](replay3.log), respectively. [Reconciliation](reconcile.log) found an exact match of 1,605 distinct batch IDs covering 1,626,215 lines. The second reconstruction reproduced every CNF hash.

## Commands and timings

Run from the audit directory on this Linux aarch64 host. I used Python 3.12.3, GCC/G++ 13.3.0, CaDiCaL 2.1.3 and drat-trim. The working directory for audit artefacts and temporary files was `audit-astra/`. The initial build used CPUs 0–5, and subsequent runs used 9 and 15–19. Affinity capped the concurrent work at six CPUs. The peak RSS for the split was 578,732 KiB. The proof-check workers each used well under 1 GiB. The following commands reproduce the steps sequentially. Solver and checker invocations for each tag are also recorded verbatim in the JSON files. Use the normal Python interpreter and keep C++ assertions enabled in the split.

~~~sh
export TMPDIR="$PWD" HOME="$PWD" XDG_CACHE_HOME="$PWD/cache" PYTHONDONTWRITEBYTECODE=1
taskset -pc 9,15-19 $$
sha256sum -c inputs.sha256
sha256sum -c tools.sha256
python3 graph.py > graph.log
python3 slots.py > slots.log
g++ -std=c++20 -O3 -march=native -Wall -Wextra crosscheck.cpp -o crosscheck
/usr/bin/time -v -o crosscheck.time ./crosscheck > crosscheck.log
python3 direct.py 7 pin > seven.cnf
./cadical seven.cnf > seven.log  # expected exit 10
python3 direct.py 6 > full.cnf
(ulimit -v 1500000; /usr/bin/time -v -o full.time ./cadical -t 90 full.cnf trial.drat > full.log 2>&1)
g++ -std=c++20 -O3 -march=native -Wall -Wextra -fopenmp split.cpp -o split
mkdir -p cubes
(ulimit -v 6900000; OMP_NUM_THREADS=5 OMP_THREAD_LIMIT=5 /usr/bin/time -v -o split.time ./split cubes > split.log)
/usr/bin/time -v -o certA.time python3 certify.py 20 34 1 > certA.log
/usr/bin/time -v -o certB.time python3 certify.py 15 20 1 > certB.log
/usr/bin/time -v -o certC.time python3 certify.py 0 14 1 > certC.log
/usr/bin/time -v -o certD.time python3 certify.py 14 15 1 > certD.log
python3 summary.py > summary.log
python3 controls.py > controls.log
/usr/bin/time -v -o replay1.time python3 replay.py 0 14 1 > replay1.log
/usr/bin/time -v -o replay2.time python3 replay.py 15 34 1 > replay2.log
/usr/bin/time -v -o replay3.time python3 replay.py 14 15 2 > replay3.log
python3 reconcile.py > reconcile.log
bash supplied.sh > supplied.log 2>&1
~~~

To verify the archived proofs without solving again, run only the three replay commands and reconciliation with the supplied index, logs, graph and case files. To regenerate the cover separately, run the split into another empty subdirectory and compare its 34 text files with the archived ones. The [case file digests](cubes.sha256) also allow direct comparison. The elapsed fields in split.log depend on scheduling.

The binaries and the source tarballs are local. [tools.sha256](tools.sha256) pins both, including the exact drat-trim snapshot. The downloads were [CaDiCaL rel-2.1.3](https://codeload.github.com/arminbiere/cadical/tar.gz/refs/tags/rel-2.1.3) and [drat-trim master](https://codeload.github.com/marijnheule/drat-trim/tar.gz/refs/heads/master). The initial build used the following commands after extraction.

~~~sh
(cd cadical-rel-2.1.3 && ./configure && make -j4)
gcc -std=gnu11 -O3 -DNDEBUG drat-trim-master/drat-trim.c -o drat-trim
~~~

For a local rebuild use [build.sh](build.sh), which disables the upstream version probe before configuration. A rebuilt binary's build timestamp can differ. The incomplete trial proof from the timed run was discarded.

### Measured times

Some certification runs overlapped one another and the case generation. The certification wall times include waiting for input files, CNF generation and compression. Subprocess sums count each invocation separately and exclude these overheads. Do not add the rows to estimate wall time.

| Operation | Seconds | Evidence |
|---|---:|---|
| Unsplit six-colour trial | 90.00 | [full.time](full.time) |
| Independent split, 5 threads | 427.27 | [split.time](split.time) |
| Catalogue and weighted-filter cross-check | 2.22 | [crosscheck.time](crosscheck.time) |
| CaDiCaL, sum over 1,605 batches | 231.158 | [index](batches.tsv) |
| drat-trim, backward pass, sum | 306.500 | [index](batches.tsv) |
| Certification runs A, B, C, D, wall | 133.30, 150.69, 78.59, 344.66 | [A](certA.time), [B](certB.time), [C](certC.time), [D](certD.time) |
| drat-trim, forward pass, sum | 295.770 | [reconciliation](reconcile.log) |
| Forward replay runs, wall | 40.70, 144.63, 69.27 | [first](replay1.time), [second](replay2.time), [third](replay3.time) |
| Supplied mutation tests | 3.79 | [mutations.time](supplied/mutations.time) |
| Full supplied verifier, 4 threads | 308.40 | [run.time](supplied/run.time) |

## Issues and limits

* **Mathematical or implementation errors in the submitted proof — none found.** I found no discrepancy in the requested graph, witness, lower bound, reductions or pruning tests.
* **Informational — scope of certification.** The submitted result is computer-assisted and correctly discloses its trust boundary. I did not rebuild Lean or audit the priority claim. The independent DRAT proofs certify the disjunctions of the surviving cases. Cover generation and the translation to SAT still rely on the arguments above, the accompanying code, compiler and execution. There is no single DRAT derivation for the unrestricted input.
* **Low severity — audit process deviation.** The first upstream CaDiCaL build script attempted a read-only `git show` to obtain a version identifier despite the no-Git instruction. The probe returned no identifier and made no repository change. I disabled the probe in the local source and in the rebuild recipe. No repository data were used.
