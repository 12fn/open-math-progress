SOUND WITH FIXES

> *This report was written by a second AI referee (OpenAI GPT-6.3 Astra, via Codex) on [audit-opus/EXTENSION.md](../audit-opus/EXTENSION.md). For publication only paths, file names, line numbers and a few words about the working files were changed, here and in the programs. Its corrections are applied in [extension.md](../extension.md).*

# Referee report on `audit-opus/EXTENSION.md`

**Theorems A and B and both knot complexities survive.** I recovered the claimed classes in independent exhaustive searches and proved the geometry directly on their face tables. In particular, the three volumes are exactly equal, and the 17-tetrahedron quotient itself has a complete hyperbolic metric. Both cutoff endpoints are excluded in their respective classes.

The principal defect is in the proof of completeness. The residual test leaves a logical gap. I would require the repair below, or an equivalent justification, before accepting the proof. No change to either gap value is needed. I take the refereed parent as given. References to its sections mean [proof.md](../proof.md). The base result is [the earlier one](../../ideal-triangulation-volume-gap/README.md).

## Findings in decreasing order of seriousness, with replacement text

### 1. Major. Complete structures and descent, proof item 4

`extgeom.py` calls `geometry.py`. Its lines 25–35 and 55–68 prove a zero for a **square subsystem** with one peripheral row per torus. A residual enclosure containing zero, however small, does not imply vanishing at that zero. For the omitted edge rows one can check the augmented rational rank including the constants. For the second peripheral rows the analogous linear inference fails. I computed the following ranks modulo the tetrahedron log relations with constants included (`strengthen.py`, `logs/strengthen`).

| Triangulation | Edges | Edges and one row per cusp | Edges and both rows |
|---|---:|---:|---:|
| Parent | 9 | 10 | 11 |
| Each of A's three | 14 | 16 | 18 |
| Orientation cover of N | 31 | 34 | 37 |

This does not rule out a geometric completeness theorem using one row per cusp. The cited code supplies no such argument. Also, producing a complete metric on a topological double cover requires an explanation of how to obtain the metric downstairs. Merely dividing a computed volume by two would leave that issue open.

**Replace item 4 with the following**, including `stationary.py` and `tables.py` from this audit with the proof.

> 4. *Geometry and minimality.* Check validity, connectivity and the cusp links of each listed table. On the table itself, including N, let $`Xz=b`$ be the tetrahedron and edge angle equations in units of $`\pi`$, with right sides 1 and 2. Let $`K`$ have columns a rational basis of $`\ker X`$. The interval certificates below and in `stationary.py` give interior solutions satisfying $`K^t\log(2\sin(\pi z))=0`$ componentwise in the sine and logarithm. Thus the logarithm vector belongs to the row space of $`X`$. The factors and corner lengths of §7 give matching horocycles across every face. This construction uses unsigned lengths and works with every vertex bijection. Each edge has angle $`2\pi`$, no exchange of ends and no axial displacement. The compact flat links, tori or Klein bottles, give complete cusps. The volume is the sum of the Lobachevsky values. For any competitor with $`k`$ tetrahedra, $`V\le k v_3`$ by §2, applied on the orientation cover and divided by two if necessary. In every listed case $`V>(m-1)v_3`$, proving minimality.

The common-angle certificate and interval test in this report are part of that replacement. They also resolve the completeness issue independently of the peripheral basis. There is also a descent argument once completeness of a positive geometric lift of the **actual table** is proved. Choose small disjoint cusp horospheres upstairs. Set $`L_{ij}=\exp(d_{ij}/2)`$ for the truncated length along each edge. In an ideal face the horocyclic segment at $`i`$ has length $`L_{jk}/(L_{ij}L_{ik})`$, as seen by placing $`i,j,k`$ at infinity, 0, 1. Indeed for height $`h`$ at infinity and horocycle diameters $`a,b`$ at 0 and 1 the three exponentiated lengths are $`h/a,h/b,1/(ab)`$, and the segment has length $`1/h`$. The sine law at corner $`i`$ now gives $`\sin\theta_{il}`$ proportional to $`L_{jk}L_{il}`$ with the same factor for all three pairs. This gives stationarity. Strict concavity forces the deck permutation to preserve the angles. The label-preserving tetrahedron isometries then glue, with the deck action on cells, so the metric descends. The direct downstairs proof avoids needing this converse.

### 2. Substantive. Wrong doubled cutoff and missing zero case, proof item 1

The one hypothesis written there gives $`2D\le0.1786`$. The stated $`0.1738`$ uses B's smaller cutoff. Also $`S\le1`$ allows $`S=0`$. **Replace item 1 with**

> 1. *Reduction.* Use the all-ideal conventions of §1, allowing Klein bottle links as well as tori in the nonorientable case. Take $`D\le0.0893`$ for A and $`D\le0.0869`$ for B. The positivity argument of §2 needs only deficit less than $`v_3`$. For nonorientable M its connected orientation cover has $`2m`$ tetrahedra, twice the volume and $`2D\le0.1738<v_3`$. The deck isometry carries straightened lifted corners to their mates and preserves the unsigned angles. Every edge has two lifts with the same degree and incidence list. Hence there are $`m`$ edges downstairs, their turns are $`2\pi`$, and the sum of the local losses is $`D`$. Equivalently lift every multiplier in (1) to both copies and divide by two. Section 3 gives $`D\ge0.044958 S`$, so $`S\ge2`$ would give $`D\ge0.089916`$. If $`S=0`$, all degrees are six and §2 on M or its orientation cover gives $`D=0`$. Conversely zero forces all degrees six. In the remaining case there is exactly one degree-five and one degree-seven edge.

### 3. Substantive. Scope and accounting of the exhaustive search, items 2–3 and lines 41–48

A closed table need not be a survivor, and the regular case is outside this search. The all-maps Python run actually begins with 391 records and 33 codes. I counted 261 and 24 after filtering reversed circuits at the start. The distributed run delays this filter. It also inherits the unconditional parent-example return at `check.py` lines 224–227. Its log has **two** such visits in addition to the two known N visits. The certified $`d_* > 0.0869`$ disposes of both. Disabling that return in `control.py` gives 2,568 late bounds instead of 2,566, zero example returns and the same single known class. The Python “states” count only calls reaching the inherited final stage.

**Replace items 2–3 with**

> 2. *Partial tables.* Use §4 with the stated multiplicities. The exterior bound counts incidences and the descent counts free ports. In the general search allow all 24 permutations extending face maps, six for a fixed source and target face. Discard a closed edge circuit whose transport exchanges its ends. An open path with reversed transport is allowed.
>
> 3. *Search.* In the positive case the closed tables left after exclusions, up to combinatorial isomorphism allowing reflection, are N alone for B, and the parent example and the three 16-tetrahedron tables for A. The orientable search uses coherent labels and odd extended permutations. Both searches use strict lower-bound exclusions and finish without any size-guard exclusion. The surviving values are strictly below the relevant cutoffs. Thus neither endpoint occurs in the class to which it applies.

**Replace the last table row and following paragraph with**

> | all face maps, 0.0869 | parent engine with all face maps | 391 / 33 initially, 261 / 24 if filtered for reversals | 174,446 | 1 after excluding the parent example |
>
> Python counts final-stage visits, excluding returns in the wrapper. Its numerical proposals are checked by integer interval inequalities. The B wrapper also permits the parent example to return twice. Its certified deficit excludes it. C++ counts recursive calls before merging. Each distinct numerical exclusion it used was checked in Arb. The size guard is a diagnostic and any hit invalidates an exhaustive run.

### 4. Proof hygiene. Constants, ranks and identification of shapes, item 6

The constants are guessed numerically in `samevolume.py`. This is harmless once the **actual** right sides are checked. I verified all 48 edge constants are 2 and all 12 peripheral constants are 0 in units of $`i\pi`$, the shape classes are disjoint up to cyclic changes, and all three multiplicity vectors agree. Add `assert c == (2 if j < n else 0)` just before `rows.append`. The quoted rank is after eliminating a log per shape.

**Replace item 6 with**

> 6. *Exact equality.* Reverse the first of the three orientations. In each table the same seven cyclic shape classes have multiplicities 4, 4, 2, 2, 2, 1, 1. For positive shapes eliminate the third principal log by the sum $`i\pi`$. For the 48 edge and 12 peripheral rows use right sides $`2\pi i`$ and 0 respectively. The resulting rational coefficient and augmented matrices both have rank seven. The Krawczyk inclusion for seven independent rows therefore gives a common positive solution to all 60 rows. Numerical clustering only proposes the substitutions. The common shapes and multiplicities give equal volumes exactly.

### 5. Corollary. Exact diagrams and rounded decimals

The printed finite decimals are approximations. The base table and §8 suffice under the allowed parent assumption. `extknots.py` alone relies on a numerical isometry test for the identification. **Replace the corollary with**

> For the KnotInfo PDs of §8, $`c(10\_32)=13`$ and $`c(12n\_783)=19`$. For $`n=12,18`$ respectively, $`nv_3-V`$ lies in $`(0.088362404983,0.088362404984)`$ and $`(0.089140360062,0.089140360063)`$. Both intervals are strictly between $`d_*`$ and $`d_2`$. The volume bound gives $`c\ge n`$, Theorem A excludes equality, and the certified table gives $`c\le n+1`$. The total with coincident endpoints becomes $`386+21+2=409`$ of 2,772.

### 6. Implementation and wording

* In `enumerate.cpp` line 25 replace `int end[2];` by `int end[2]{};`. The implicit copy at line 30 can copy indeterminate integers for circuits, even though branching uses ends only for paths. The initialized build reproduced every relevant certificate and the full search log byte for byte (`safer.sh`).
* Replace the last clause of line 13 by “each with two cusps and a unique 16-tetrahedron all-ideal triangulation up to combinatorial isomorphism, allowing orientation reversal.” In line 7 specify “connected, cusped, complete, finite-volume hyperbolic 3-manifold” as in the parent.
* Replace the first four sentences of **Limits** by “These are verified cutoffs. With branching order 1 at 0.0894 the orientable search hit the size-40 guard 13,503 times. The general search finished at 0.08698 and 0.08699 with this order and hit that guard at 0.087. These observations establish neither an infinite search tree nor accumulation of deficits.” I reproduced the first count and observed the latter behavior in exploratory runs (`logs/limit-*`, `logs/stop-*`). Guard hits only show unfinished branches.

## Verification record by claim

### Orientation, charge and partial gluings — pass with the qualifications above

The orientation cover is taken on the manifold with ideal vertices deleted. An open edge is an interval even when its two ideal ends belong to one cusp. Its two lifts have identical stars locally along the edge. Equivalently, a small meridian bounds a disk through an interior point, so one turn lifts to one turn. One cannot count cusp vertices by doubling them when a Klein bottle lifts to a single torus. The edge argument avoids that mistake. Independently, the compact core has Euler characteristic zero by doubling and its boundary has Euler characteristic zero. Coning each link adds one. Counting coned vertices, $`2m`$ faces and $`m`$ tetrahedra gives $`m`$ edges.

The straightening labels are the unique parabolic fixed points of lifted ends and hence equivariant also under orientation reversal. The deck isometry reverses ambient orientation and the orientation of the lifted source, preserving signed contributions in coherent conventions. Positivity and angles follow from §2 on the cover. Every term of (1), including the opposite-pair weights with repeated occurrences, doubles and $`S_{\rm up}=2S`$. No lift of a minimum has to be minimal. I used the §3 constant only, with no extrapolation of the parent's enumeration.

The exterior term is the number of missing seven-edge incidences times the maximum cost per incidence over the 26 nonzero triples in $`\{0,1,2\}^3`$. This requires the **exact** intersection with the seven-edge. In C++ every occurrence is labelled, and a length-six open six-path used as a column already accounts for its entire final edge. It can only close directly. In my search only finished six-circuits receive weights.

For descent, pairing the two exposed faces together partitions total length nine into closed sixes, impossible. Any other old mate adds at least two occurrences to the five-path since the unique singleton has both ends on the exposed pair. A fresh mate forces its next face to the other exposed face. The four other glued edges are distinct. The opposite edge supplies the sole new singleton, and the remaining paths have lengths five and three. Two ends of the new five on one face require at least two more occurrences. Otherwise port counts restore the same pattern, consuming one tetrahedron of the proposed finite completion. This proof survives arbitrary permutations and repeated tetrahedra.

A closed reversal identifies distinct interior points on the local edge and violates §1. For odd extended maps the ordered edge frame changes by the face permutation and an interchange of the transverse vertices at each step. Their product is even, so a return fixing the transverse frame cannot swap the endpoints. The distinction matters. The rerun of `ext_nonor.py` saved `fLLQcaddeeenrxejh`, of degrees 5,6,6,6,7. In `logs/control` its invalid six-circuit returns in tetrahedron 0 from ordered endpoints $`(1,3)`$ to $`(3,1)`$ with the same transverse frame. Regina independently marks the edge invalid. I found no parity condition missing in the general case.

### Independent exhaustive enumeration — pass at both inclusive cutoffs

[frontier.py](frontier.py) is a fresh implementation with no code, tables, proposed multipliers, signatures or certificates of others as inputs. It stores the boundary as paired **ports** with an endpoint flip bit and a tuple of occurrences. Sewing two sides splices their two trails, composing the bits by XOR with the map's flip. If the ports were partners the circuit closes and the total bit tests reversal. Updating one pair at a time also covers several joins on the same trail.

* Start with local edge 23. Extend its open component from one end, allowing every distinct free mate, including on the same tetrahedron, and one fresh tetrahedron. At full length only direct closure is possible. Any fresh gluing normalizes to the fixed transposition by relabelling, evenly in the orientable case. Retain the degree-five closures free of reversed circuits. Merge only at this stage by explicitly propagating a bijection from a proposed image of the initial tetrahedron and checking free faces, all maps and the distinguished edge. In the odd-map case the relabelling parities agree across a connected table. The independent all-maps generator allows even the central edge to return reversed before filtering, so its 531 rejected raw records include central reversals omitted from the Python frame generator at the outset.
* Enumerate subsets of remaining components for the intersection with the seven-edge. Require a closed seven, an open seven, or a length-six path ending twice on one face to be marked if present. A closed six stays unmarked. All admissible empty intersections were excluded by certified bounds, enforced by an assertion. Follow one seed mark until closed. Reject incompatible original occurrences, marked totals above seven and improper circuits. A disjoint path already longer than six cannot join even one mark. A valid seven-closure must contain all marks.
* Finish by full-length closures, descent, support tests and all mates of one selected free facet. No merging occurs here. Every decision fixes a pairing, and at every step an actual completion can follow a child unless excluded. The size assertion aborts the proof if exceeded. When the boundary is empty, dual connectivity precludes unseen tetrahedra. Every unexcluded closed leaf is output without a whitelist.

For the numerical test, finite differences and least squares propose dyadic multipliers on grids $`2^{-11},2^{-20}`$. For each weight triple normalize to $`(0,u,v)`$ in sorted order. Construct the triangle $`(0,1,z)`$ with $`|z|=e^{u-v}`$, $`|1-z|=e^{-v}`$, checking positive squared height. Its angles opposite sides proportional to $`(1,e^u,e^v)`$ make $`-\log(2\sin\theta_j)+w_j`$ constant by the sine law. Strict concavity gives the exact support supremum. I evaluated the Lobachevsky sum by §7 with 112-bit Arb balls, cross-checked against Bloch–Wigner, and included the exterior maximum up to permutation. Unusable proposals leave a branch alive. Only a proved **strict** comparison with the rational cutoff prunes. Equality or overlap must continue.

| Independent counts | All at 0.0869 | Orientable at 0.0893 |
|---|---:|---:|
| Five-stars / isomorphism classes | 261 / 24 | 141 / 15 |
| Markings / early bounds | 2,856 / 2,774 | 2,627 / 2,539 |
| Seven-growth calls / completed roots | 79,465 / 222 | 13,620 / 174 |
| Final visits / largest size | 205,906 / 22 | 430,178 / 25 |
| Forced / ordinary branches / descents | 18,193 / 2,635 / 2 | 51,460 / 7,862 / 2 |
| Certified support exclusions, all stages | 5,494 | 12,097 |
| Minimum accepted bound exceeds | 0.08690137934828 | 0.08930004737609 |
| Full tables / surviving visits / distinct survivors | 7 / 2 / 1 | 18 / 6 / 4 |

See `logs/general`, `logs/oriented` and `logs/tables`. The latter checks reciprocal maps, reconstructs every surviving table, and checks isomorphism to the decoded signatures. Both general visits give N. The oriented multiplicities in order parent, A1, A2, A3 are 2,2,1,1. A1–A3 refer to lines 23–25 of the extension.

### The first referee's computations — reproduced

In scratch copies I compiled the distributed C++ with GCC 13.3, `-O2 -std=c++17`. I ran both orders with `strip`, size guard 40, writing fresh certificates, and compared the uncompressed bytes to each archive before running `leafcheck.py` with assertions enabled. The map code includes all six labels per tetrahedron, full transported permutations, free markers and neighbour indices. The free marker 99 is distinct at these sizes. The initial mask fits in a long. All three previously unassigned edges of a new tetrahedron are marked in all compatible ways. The recording and pruning predicates both use the same strict test with a positive margin. The archives alone certify inequalities, so reproducing their connection to the actual tree matters.

| Class | Calls in orders 1 / 2 | Maxima | Distinct strict certificates | Classes in each |
|---|---:|---:|---:|---:|
| A | 44,036 / 35,604 | 24 / 25 | 14,673 / 13,193 | 4 |
| B | 16,038 / 15,074 | 22 / 24 | 4,010 / 3,956 | 1 |

The Python runs with arguments 89300 and 86900 gave 513,803 and 174,446 visits, maxima 24 and 22, weakest bounds above 0.08930011890 and 0.08690176319. I checked the two JSON whitelists against the independent output, including both copies of N. I reran `extgeom.py` on fresh output, `samevolume.py`, `distinguish.py` and `extknots.py`. See `logs/cpp`, `logs/arb`, `logs/python-*` and the named logs. No support, branching or enumeration conclusion depends on the optional larger-cutoff experiments.

### Geometry, H1 and exact equality — pass with repair 1

`tables.py` and `logs/tables` give the complete signatures and confirm connectivity, validity, ideal vertices, orientability, link types, integral homology and degrees. Each table has a five, a seven and all remaining degrees six. A1, A2, A3 have two tori and respectively $`\mathbb Z^2,\mathbb Z^2\oplus\mathbb Z/3,\mathbb Z^2`$. N is nonorientable, has three Klein bottle links, and has $`H_1=\mathbb Z\oplus(\mathbb Z/2)^2`$. I also reconstructed its connected 34-tetrahedron orientation cover by switching sheets precisely across even extended maps. Its signature agrees with the triangulation used for the first referee's cover computation. The 16-tetrahedron inputs likewise retained their signatures.

Here are details of the independent certificate in [stationary.py](stationary.py). The table decoder supplies only face permutations. I followed transverse circuits with ordered endpoints, built the affine constraints with multiplicities, and used exact rational elimination. For N the 51 angles have 20 free coordinates. For the parent there are 30 and 11. The new tables require their own rank calculations because the dimension test in `witness.py` assumes one cusp.

For A, let $`P_i`$ copy 21 proposed common angle entries into the 48 slots for table $`i`$. Floating fits suggest the zero-one matrices only. I imposed **all** $`X_i P_i z=b_i`$ together. This consistent rational system has rank 14. The rows of the stacked $`K_i^tP_i`$ have rational rank seven. Thus for $`z=c+Lx`$ parametrizing the affine solutions, only seven independent log-sine equations remain in seven variables. The substitution works because entrywise log-sine commutes with copying. It imposes stationarity in each **full** angle space, including directions that break the proposed equalities. Maximizing only within a symmetric subspace would be insufficient.

For both constructions write $`F(x)=H\log(2\sin(\pi(c+Lx)))`$, using a row basis of the stacked log equations for A and $`H=K^t,L=K`$ for a single table. At 240-bit precision take a dyadic center and radius $`r=2^{-144}`$ in the sup norm. The code verifies interior angles throughout the box, invertibility of a midpoint preconditioner $`Y`$, $`\|YF(x_0)\|_\infty<r/4`$ and $`\sup\|I-YF'(x)\|_\infty<1/4`$ by absolute row sums. Hence $`x-YF(x)`$ maps the closed box strictly into itself and contracts. Its fixed point solves every equation. The row-space argument of §7 gives a metric directly even with the arbitrary parities in N. In particular the corner side in face $`ikl`$ is $`\eta L_{kl}/(L_{ik}L_{il})`$, independent of the side from which the face is approached.

All 21 entries were separated by interval comparisons. Coherent tetrahedron signs determine cyclic order of the three opposite pairs. The three cyclic multisets coincide after reversing A1, with seven distinct triples of multiplicities 4,4,2,2,2,1,1. Thus there really is **one** volume. This also checks the orientation qualification in item 6. The separate complex-log solution passed the strengthened tests in `strengthen.py`, including the nonsingular preconditioner and augmented rank.

The following are truncated lower endpoints, each with upper endpoint obtained by adding $`10^{-22}`$, rounded out from `logs/stationary`.

| Table | Volume | Deficit |
|---|---:|---:|
| Parent | 10.0612490759056668659291 | 0.0881669881908693842828 |
| A1, A2, A3 | 16.1498411806248443596977 | 0.0892245219296136406415 |
| N | 17.1671622604901623240571 | 0.0868450484739493013032 |

### Minimality, isometry and uniqueness — pass

The strict volume bound in replacement 1 proves the 16- and 17-tetrahedron minima, including against competitors with singular straightened tetrahedra. The equal volumes alone cannot distinguish the three. I reran `distinguish.py` and independently assigned bits to dual face crossings in [tables.py](tables.py). Normalize on a dual spanning tree, require XOR zero around every dual two-cell and enumerate every nonzero solution. This lists connected two-sheeted covers exactly once as covers since tree normalization removes the sheet choices and the trivial character gives the disconnected cover. I built each lifted gluing table and computed homology and cusp count with Regina. Write $`(r,t,k)`$ for $`H_1=\mathbb Z^r\oplus\mathbb Z/t`$ and $`k`$ cusps, with $`t=1`$ for no torsion.

| Base | Multiset of connected double covers |
|---|---|
| A1 | (2,3,2), (2,13,2), (2,39,2) |
| A2 | (2,48,2), (3,3,3), (3,3,3) |
| A3 | (2,16,2), (3,1,3), (3,3,3) |

Every isometry induces a bijection preserving these data. Thus the three are pairwise distinct even allowing reversal. A competitor at the same minimum on any of them has the same deficit and must occur in the exhaustive list, hence must have that very table up to relabelling. Conversely a table determines the underlying manifold, and complete finite-volume hyperbolic structures are unique up to isometry by rigidity as used in §2. For N one may apply rigidity on orientation covers to the lifted homeomorphism. Its isometry representative intertwines deck involutions by uniqueness in the homotopy class and descends. Only N remains at B's positive value. Since N is itself nonorientable and its deficit is smaller than $`d_*`$, both the unrestricted and nonorientable positive gaps follow. No statement about uniqueness of a marking is implied.

### Knot minima and count — pass

The two rows of `previous.tsv` already give the intervals and upper bounds in replacement 5. I additionally copied `10_32.json` and `12n_783.json` from the certificates of the earlier result named in §8. These records are included here. [knotcheck.py](knotcheck.py) checks the PDs against database-knotinfo 2026.12.16, replays 17 and 45 moves and final relabellings with the base verifier, matches the whole rows, then checks the volumes again by the parent integer method. The respective $`nv_3-V`$ values lie in $`(0.08836240498392540,0.08836240498392541)`$ and $`(0.08914036006240964,0.08914036006240965)`$. These are deficits at the hypothetical smaller sizes. The actual $`d(M)`$ in each case is larger by $`v_3`$. They are the only rows whose old deficit intervals meet the open range from 0.088167 to 0.0893. The 386, 21 and 2 successes are disjoint. See `logs/knots`.

## Reproduction and scope

Use Python 3.12 with [dependencies.txt](dependencies.txt), Bash, g++, and xz. From this directory run `bash reproduce.sh` with the dependencies installed in an active environment or in `env/`, and the folder of the earlier result beside this one or named in `EARLIER`. It makes a fresh temporary copy, sets temporary and cache paths and runs the tests with assertions on. The optional argument `limits` adds the exploratory runs. I tested the full default replay and separately ran the limits experiments. Every default replay log matched the corresponding first-run log byte for byte. For the independent searches alone run `python frontier.py general` and `python frontier.py oriented` with one BLAS thread. Completed logs are in [logs/](logs/). No file needs editing.

**What I did not check**

* I did not re-referee the parent, the base topology lemmas, the remaining 2,770 diagram certificates, or the underlying straightening and rigidity theorems. I used the parent for the old table and previous 21 improvements.
* I did not verify the external libraries, compiler, interval arithmetic implementation or hardware formally. The independent geometry and search use Python-FLINT, also used by the first referee's ball tests. The parent integer search provides a separate arithmetic check on exclusion.
* I did not classify the regular manifolds, investigate triangulations with additional finite vertices, certify higher cutoffs, prove divergence or accumulation, or test priority or novelty. The cusp, homology and identification claims here concern the listed signatures and the two specified PDs.
