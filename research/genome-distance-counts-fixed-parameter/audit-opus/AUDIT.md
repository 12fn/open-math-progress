# Hostile audit: genome distance counts in f(k)(n+1)^10

Auditor: Claude Opus (agent), 22 December 2026. Read in full: TARGET.md, proof.md, parameter.md, README.md. Code opened only after my own counters were written.
Hashes audited: proof.md `cec1ca0a…`, parameter.md `fdeee29e…`, fpt.py `62e8dc5e…`, evaluate.py `5f0280c8…`, systems.py `48712dd3…`, boxes.py `dd6149d9…`.

## Verdicts

| Statement | Verdict |
|---|---|
| Main theorem: whole table in f(k)(n+1)^10 bit operations, f computable (proof.md §§1–5) | **SOUND** |
| Scalar recurrence, second route (proof.md §6) | **SOUND** |
| f(k) = 2^{O(k² log 2k)} (parameter.md) | **SOUND** on paper; no program implements it |
| Packing reduction and bounded boxes (proof.md §2, parameter.md A) | **SOUND** |
| fpt.py output | Correct on every case compared; not a proof of the program |
| Lean files | **NOT CHECKED** (not rerun, statements not audited) |
| Base inventory identity (2) and distance formula (1) | Not re-proved. Refereed earlier; my raw BFS and contraction agree with them on small n |
| Novelty against the literature | **NOT CHECKED** beyond the remarks below |

I found no mathematical error. The defects are missing attribution and possible misreading of what was tested (see "Problems").

## Line-by-line attack

**(1) Packing.**
- Minimal groups have size at most q−1 for q ≥ 2. The partial sums, including the empty one, are distinct mod q, because deleting a zero-sum block leaves a nonempty good group. q = 1 is treated separately (every cycle scores) and is right.
- Preference (score, then lexicographic) is a translation-invariant total order. Each finite fiber therefore has one preferred vector, ties included. Discards are columns, so every inventory has a fiber. The completion in §2 is confluent and terminates (Dickson's lemma).
- Capping at H = 2t·q!·q^q (parameter.md A) is right. A minimal integer kernel vector of [V,−V] is a combination of at most 2t cofactor vectors, each with entries ≤ q!q^q. If a coefficient is ≥ 1, minimality forces equality. Otherwise every entry is < H. If all summands favoured the original vector, so would the total. So a noncanonical vector contains a noncanonical subvector with entries ≤ H, and this survives capping.
- The dynamic program over inventories of size ≤ B_0 is exact, since a subvector of a canonical vector is canonical. t ≤ 4^q + q gives B_0 ≤ 2^{O(k log 2k)}, and (B_0+1)^q is the claimed F.

**(2) Recurrence.**
- (5) is a termwise bijection l = l' + c. The falling factorials vanish exactly where l' or l gives a negative inventory. (6) is |v(l)| = m.
- §3 degree argument (one variable assigned to each choice of factors) is correct. The only m on the left is on the low-degree diagonal, so the leading coefficient of the determinant is the selected minor.
- §6 count is right: L^{q+2} functions against (DL)^{q+1} = D^{q+1}L^{q+1} slots with L > D^{q+1}. Choosing the least total order kills every other multi-index. The surviving polynomial p_r is nonzero because falling factorials have distinct degrees. Order, degree and construction depend only on k.

**(3) Exceptional indices.**
- parameter.md B is the riskiest part and it holds. I checked: covered e lie in W; the complement of S spans the dual, else a chosen shift is supported in S and e covers it; the all-P vector covers everything, so uncovered e in the first stage has |e| < M; for i outside S, e_i + 1 ≤ P, so the descending induction stays in range; Cramer's rule gives |Σv_i| ≤ B_*, so h_m is nonzero at the common point for m > B_*; in the second stage degree does not grow and the excess falls by one.
- U > every relevant minor, and the matrix at ε = U is congruent mod U to the one at 0. So full rank survives for each B_* < m ≤ n. The point depends on n; that is legitimate since the symbolic equations do not.
- Substitution (8): each U_m[p] is homogeneous of degree m in A, so the T^m coefficient is exactly its value at A = L. Every nonconstant choice strictly raises the T or Z exponent, so one numeric matrix solves every layer.

**(4) Bit cost, recounted.**

| Item | Cost |
|---|---|
| Layers (m, T, Z) | N³ |
| Auxiliary slots per layer | N³ |
| Shifts per multiplication by L_r | N |
| Arithmetic operations | F·N⁷ |
| Bits per slot | F·N log N (including A* = U^{w_i}, which has F log N bits, raised to a power ≤ m) |
| Schoolbook product: the multiplier in (9) also has O(N log N) bits | F·N² log² N |
| **Total** | **F·N⁹ log² N ≤ F·N¹⁰** |
| Tape scans: N³ layers × N⁵ stored slots × N log N bits | F·N⁹ log N |
| W table | N⁵ operations, so N⁷ log² N |
| Rank selection and inverses at each index | F·N log³ N |

(9) is correct and all scaled moments are integers, so denominators do not accumulate; exact division by the determinant is justified by uniqueness. Exponent 10 is honest (9 + ε is what is proved).

**(5) f(k).** M = q³q!q^q, B_1 and B_* are 2^{O(k log 2k)}. Monomials (M+1)^q, boxes, and merged descendants (start, score, ≤ q of t columns) are 2^{O(k² log 2k)}. Merging is essential and is stated. J!(K_0N)^J has F log 2N bits. Rank is by elimination, not by listing minors. The bound holds.

**(6) Uniformity.** Preprocessing, initial values, the choice of the point, all h and d, k > n and zero cells are covered. This meets TARGET.md's success rule. It is the statement claimed.

## Independent computation

All my counters are separate from the project's code.

- `bfs.py`: literal search. Vertices are all matchings; a move rematches at most k adjacency edges.
- `indep.py`: contracts gene edges on cycle types and scores packings by brute force over residue vectors (q ≤ 8) or actual parts (larger q).

| Check | Result |
|---|---|
| BFS vs indep: n ≤ 6 with all k ≤ n+2, and n=7, k=3 | identical |
| fpt.py vs indep, shortcuts **off**: n = 1..12, k = 2..6 (so k > n included) | 60/60 |
| fpt.py vs indep, normal mode: n = 1..12, k = 7, 8, 9, 12 | 48/48 |
| Shortcuts off, larger: up to n=30 (k=4,5), n=28 (k=6), n=24 (k=2), n=20 (k=3), and n=8 and 14 with k=7 | all equal |
| Shortcuts off, five nonzero centers | all equal |
| Recurrence really used | e.g. n=28, k=6: 614 regular solves, 106 by direct enumeration; n=14, k=7: 762 and 468 |
| parameter.md A rebuilt from scratch: q=2 with the true H=48; q=3,4,5 with small caps 3,4,5 | each inventory covered once, score right |
| parameter.md B rank claim: 150 random boxes (12 with tied shifts), two m > B_*, ε = 0 and 3 | full rank every time (mod 2^61−1, which certifies full rank over Q) |
| Mutations of the box list | dropped or duplicated boxes detected; see note |

Note on mutations: raising a box's score by one leaves every distance unchanged (or trips an index error in the box containing the reference). This is arithmetic, not a bug. The leftovers never sum to 1 mod q, so ⌈(n−s)/q⌉ cannot see s → s+1. Agreement of distance tables is thus a slightly weak test of s. The scores themselves were tested separately by the box rebuild.

## Is it non-trivial?

Moderately. TARGET.md already named the route (rational graph series, D-finite closure, perturbation), and the pieces are standard.

- The qualitative theorem has a one-page proof, and proof.md §6 is essentially it: s has a rational graph series; its multinomial transform satisfies a recurrence in m; read off the top T-degree. I know no shorter argument.
- **I found no simple bounded-state dynamic program.** One simplification exists and is not in the write-up. A residue pair {r, 1−r} can always be packed greedily: if r and 1−r lie in different groups G, G', replace them by the pair and the remainder of G ∪ G', which again sums to 1; the other cases are immediate. So only the differences b_r − b_{1−r} matter, up to bounded data when r = 1−r. This gives a direct DP of exponent about k/2 + O(1), still not FPT.
- For q = 4, 5, 6, an online scorer of the residue counts must distinguish at least 2N+1, 4N+2, (2N+1)² states for counts up to N (`states.py`, finite windows). So for these q the natural one-pass DP needs unbounded state, with exponent already 2 at q = 6. This is evidence against that approach, not a lower bound for all algorithms.

The new content is the combination, the absolute exponent with all bit costs, and the explicit f(k).

## Problems to fix (none affects correctness)

1. **Missing credit, proof.md §2 and parameter.md A.** The "finite completion" is Buchberger/Conti–Traverso for the toric ideal of V, the boxes are a standard-monomial (Stanley) decomposition, and H is the usual Graver-type degree bound (Sturmfels). Present them as known. (Attributions from memory; confirm references.)
2. **Missing credit, proof.md §6.** The pigeonhole elimination is Lipshitz's argument for diagonals of D-finite series. Woods is cited in TARGET.md but not in proof.md. Equation (5) is a contiguity relation for an A-hypergeometric sum.
3. **README.md, opening and "Evidence".** The program does not implement parameter.md and does not demonstrate exponent 10 or the k-dependence. README.md says so lower down; any public abstract must too. Forced k=7 at n=8 already takes 108 s with 1,483 systems.
4. **proof.md §6, "an independent proof" (§7).** It is independent only for the recurrence. It shares §§1, 2, 4, 5.
5. **verify.py / check.log.** Shares the chromosome moments with the base. The present audit removes that dependence for the pairs listed above.

## Correct public statement

> There is one deterministic algorithm that, given n ≥ 1 and k ≥ 2, computes for all h and d the number of signed multichromosomal circular genomes on n genes (adjacency matchings) with h chromosomes at k-break distance d from a fixed unichromosomal circular genome, in 2^{O(k² log 2k)}(n+1)^{10} bit operations, preprocessing included. A k-break rematches at most k adjacencies and intermediate genomes may have any number of chromosomes. The proof is on paper. The cycle inventory is due to Alexeev, Pologova and Alekseyev, the distance formula to Alekseyev and Pevzner, and the recurrence step uses standard toric and D-finite elimination. A companion program using smaller systems agrees with independent counts on small cases; it is not an implementation of the stated bound. No claim of priority or practicality for large k.

## Commands

~~~sh
cd audit-opus
python3 bfs.py 6 > out/bfs.txt            # under systemd-run, MemoryMax=4G
python3 bfs2.py 6 4; python3 bfs2.py 6 5; python3 bfs2.py 7 3   # out/bfs_extra.txt
python3 indep.py n,k ...                  # diffed against both files
python3 compare.py small                  # out/cmp_small.txt
python3 compare.py big 16,6 20,3 20,4 20,5 20,6 24,2 24,4 24,5 28,5 30,4 30,5 24,6 14,4,1,1 14,5,1,1,1 14,4,2,3 12,5,2,1,3 10,6,1,1,1,1 28,6
python3 compare.py big 8,7 14,7           # out/cmp_k7.txt
python3 rank_test.py; python3 boxes_test.py; python3 states.py; python3 mutate.py; python3 mutate2.py; python3 mutate3.py
~~~
