# Referee audit: exact growth function of real decision stumps

Auditor: Opus (adversarial referee), 2026-12-20. Target: `README.md`, `proof.md`, `lean/*.lean`, `certs/`, checkers.

## Verdict: **SOUND**

I tried to break it and couldn't. The upper bound is elementary. The construction proof holds up line by line. Lean 4.33.1 rebuilt all 8 modules from source in a fresh directory and the kernel accepted them, with only the standard axioms. My own brute force agrees with the formula everywhere I could reach, including the new regime at m = 8, 9 with ℓ ≥ 5. The only issues are low-severity presentation and scope items.

## 1. The hypothesis class

I couldn't fetch the source PDF from here (no network). So I pinned the class down from the quotes in `scout/SHORTLIST.md` #2, `README.md` and `lean/faithfulness.md`, and checked it against the structure of bound (4). The class is:

* A stump is one coordinate i and a real threshold θ. The two leaves get labels, so both orientations are available. Ties are handled as `x_i ≤ θ`. The repo defines `side` as `below` or its complement.
* π_T^2 counts unordered partitions {S, S^c} with both parts nonempty. The binary growth also counts the two constant labelings, which come from equal leaf labels or an out-of-range θ. That gives 2 + 2π. With n labels it is n + n(n−1)π.
* The sample is m distinct points in ℝ^ℓ.

`README.md`, `proof.md` and `Growth.lean` all use exactly this class. Ties within a coordinate only coarsen the available cuts, so they can't help. My random tie-heavy test confirms this (below). Distinct points with tied coordinates are covered by the Lean upper bound, which holds for *all* samples, not only injective ones.

## 2. Independent brute force (my code: `brute.c`, `mycheck.py`)

Model: a general-position sample is a tuple of ℓ permutations. A side is a prefix or suffix of length 1..m−1. I counted canonical sides (the side containing point 0). The first permutation is fixed to the identity, and the others are taken up to reversal as a multiset.

**Exhaustive.** Every one of these matches the formula exactly (log in `exhaustive.log`).

| m | ℓ exhaustively searched |
|---|---|
| 2–5 | all ℓ up to saturation (ℓ = 1..4 at m = 5) |
| 6 | 1–4, including intermediate ℓ = 4 (7.8M tuples) |
| 7 | 1–4, including intermediate ℓ = 4 (2.67·10^9 tuples) |
| 8 | 1–3 (2.0·10^8 tuples at ℓ = 3) |

**Search.** Hill climbing with random restarts, using no certificates, reached the formula exactly every time (log in `hc.log`). Cases covered:

* m = 8, ℓ ∈ {3, 4, 5, 6, 7, 8, 10, 12, 15, 20}
* m = 9, the same ℓ values
* m = 10, ℓ ∈ {6, 30}
* m = 11, ℓ ∈ {8, 40}
* m = 12, ℓ = 10

A search can't certify the upper bound, but the upper bound is the trivial part (see §3).

**Certificates, re-checked independently.** `mycheck.py` turns each order into real coordinates, sweeps every midpoint threshold in both orientations and counts distinct labelings, constants included.

* All 98 lines of `matching.txt` pass.
* All 98 prefixes of `nested.txt` pass.
* All 88 intermediate cases (m = 8, ℓ = 5..34 and m = 9, ℓ = 5..62) are covered.
* 20,000 random tie-heavy real samples (m ≤ 9, ℓ ≤ 5) never exceeded the formula.

## 3. Proof, line by line

**Upper bound.** For a fixed feature and orientation the sides form a chain, so each (feature, orientation) contributes at most one side of each size j. That gives at most min(2ℓ, C(m,j)) sides of size j. Each partition contributes exactly two sides, even when balanced, because S ≠ S^c. Correct.

**Reduction to chains.** An order yields a prefix chain A_1 ⊂ … ⊂ A_r and a suffix chain B_1 ⊂ … ⊂ B_r with A_r ∩ B_r = ∅. Levels above r are complements of levels below, so distinctness at levels 1..r suffices. The gluing goes A chain, then the middle point if m is odd, then B reversed. Correct.

**Matching lemma.** I checked each step:

* A bipartite odd set has cut weight ≥ 1, by the colour-class degree difference. Correct.
* Take a minimum odd cut A, of minimum cardinality among ties. If σA overlaps A without equalling it, uncrossing gives a contradiction. When |A ∩ σA| is odd, use submodularity on A∩B and A∪B (A∪B is odd, so it isn't V). When it is even, use posimodularity on A\B and B\A. Correct.
* The final step is the standard Tutte count: odd components each have cut ≥ 1, and the total is bounded by the weighted degree of U. Correct.

**Routing network** (t ≤ W_r). I recomputed every weighted degree and all are 1:

* starts: 1
* rank-j inputs: (t/W_j) + (1 − t/W_j)
* lower outputs: internal weight plus t/W_j upward
* top outputs: t/W_r, split over C(m−r, r) disjoint partners

The order is even. Transpositions preserve the weights by symmetry.

* **Property 1.** A vertex not fixed by (a b) has a label containing exactly one of a, b. Colour by membership of a, flipped on inputs. Then internal edges, containment edges (bits agree, one end input and one output) and disjointness edges (bits differ, both ends outputs) all join opposite colours. Correct.
* **Property 2.** All r-sets form one S_m-orbit. The side without top outputs has only output–input edges, so it is bipartite. Correct.
* **Path extraction.** Used sets per rank stay at t, there is no merging at inputs, and the top pairs have disjoint ends. Correct.

**Saturation** (t > W_r). This is the disjointness graph, plus a universal vertex when W_r is odd (possible only for odd m). The degrees check out. Also ⌈W_r/2⌉ ≤ ℓ. Correct.

**Downward Hall.** At level j ≤ r−1 the expansion ratio is (m−j)/(j+1) ≥ 1. Distinct upper sets get distinct chain occurrences. Correct.

**Lean faithfulness.** I read `Orders.lean` and `Growth.lean` in full and grepped every module for sorry, axioms and native_decide.

* `Sample m l = Fin m → Fin l → ℝ`.
* `side` is `x_i ≤ t` or its complement.
* `sides` filters 1 ≤ |s| < m.
* `splits` is the image under the unordered pair {s, s^c}.
* `binary` is sides ∪ {∅, univ}.
* `theorem7` and `growth` are `IsGreatest` over injective samples.
* `exact_counts` proves 2·splits = bound, so the ℕ division `/2` in `theorem7` loses nothing.

The statement is faithful to the claim. The grep found no `sorry`, `axiom`, `native_decide` or `implemented_by`.

**Rebuild.** `check.sh` run on copies inside `audit-opus/` under a 6G cap. Result: `Lean checks passed`. All three theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## 4. Their checkers

* `check.py`: exit 0. matching, nested and extra all pass, covering m = 2..12.
* `mutate.py`: exit 0. All negative controls rejected.
* `lean/check.sh`: passes, as above.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | README.md §Statement; audit §1 | Low | I could not check the source PDF here. The class is pinned from the quoted text and from the form of (4). It is consistent everywhere, but before publication someone with network access should confirm Definitions 5 and 6 and eq. (1) against arXiv:2210.10781, pp. 8–10. |
| 2 | README.md / proof.md, multiclass formula n + n(n−1)π | Low | This is on paper only and not in Lean. It is trivial given the binary result, but the trust section should keep saying "paper only". It does. |
| 3 | proof.md, matching lemma, uncrossing sentence ("These inequalities count … as the slack") | Low (exposition) | The slack terms are 2w(A\B, B\A) for submodularity and 2w(A∩B, exterior) for posimodularity. That is correct but tersely worded. A referee will want it written out. |
| 4 | lean/faithfulness.md vs proof.md, saturation | Info | Lean uses a different saturation argument (through_middle on ⌊W_r/2⌋ features plus a leftover pairing) from the paper's extra-vertex argument. Both are valid, but the paper should mention that the formal route differs. |
| 5 | README.md "88 cases singled out in the source" | Low (wording) | The source states a general conjecture. The 88 cases (m = 8: ℓ = 5..34, m = 9: ℓ = 5..62) are the first gaps left by the source's proven regimes. That count is correct, but it was derived by the scout, not enumerated by the authors. |
| 6 | PRIOR_WORK.md / NOVELTY.md | Medium (process, not math) | The priority check is admittedly non-definitive because of citation-list rate limits. The novelty-gate policy says to re-audit before publishing. The maths is not affected. |
| 7 | CONJECTURES.md | Info | The single-list "nested" strengthening is verified only for m ≤ 12, and it is correctly labelled conjectural. |

No correctness issue found.

## Artifacts

* `brute.c`: exhaustive and hill-climbing search (the binary has been removed)
* `mycheck.py`: independent certificate and tie checker
* `exhaustive.log`, `hc.log`, `lean.log`

Cleanup: the build copies and the binary are deleted. No `.lake` directory or venv was created.
