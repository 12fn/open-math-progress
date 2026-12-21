# Referee audit: signed circular Hultman distributions in polynomial bit time

**Verdict: SOUND.** Small caveats only, none of them mathematical.

Auditor: Opus (hostile referee), 2026-12-21. Everything below was produced by code I wrote in this folder. `hult.py` re-implements (9)–(11) from proof.md alone and uses no prefix trick. `brutej.c` does literal enumeration of genomes. `proofcheck.py` and `insertion_check.py` are SymPy checks of the proof's identities. `joint_modp.py` evaluates the n=64 certificate at random points. `timing.log` records the timing runs. The only grind code I executed is `signed.py`, and only to time it and diff its output.

## 1. Output correctness

| Check | Method (mine) | Range | Result |
|---|---|---|---|
| Both distance rows vs base/ | `hult.py rows 64`: plain sum (10), recurrence (9), formula (11) with exact division asserted, positivity and the row mass 2^{n-1}(n-1)! asserted | n = 1..64, A264615 and A264617 | **128/128 rows identical** |
| Full joint histogram (o, r1, r2) vs literal genomes | `brutej.c`: every rooted signed word (gene 1 first, +), literal breakpoint graph vs the identity, histogram of #odd half-lengths, #≡1 and #≡2 mod 3 | **n = 2..10** (185,794,560 genomes at n=10) | **exact match at every n** |
| Per cycle type, formula (7) vs literal genomes | `proofcheck.py`: λ_n R_p via my W_n table, divided by (n−1)!·2^ℓ·z_p, compared with a Python literal enumeration of types | n ≤ 7, all partitions occur | 0 mismatches |
| joint64.tsv certificate | Σ count·u^o v^{r1} w^{r2} mod 2^61−1 at 4 random points vs my `modp` evaluation of (11) | n = 64, 2,625 entries | 4/4 equal; mass = 2^63·63! |
| Their signed.py vs mine | diff of both rows | n = 64 (also timing runs) | identical |

The base audit's one open gap was this: there was no exact check of the new signed rows outside the two base recurrences, and brute force stopped at 11. This grind narrows that gap without closing it. The new formula is a third route (an operator on R_j = x^j+y^j−2z^j with a single functional). It agrees with base/ on all 128 rows through 64. Its mathematical input is still the KV contraction (2), so it is not fully independent of base `check.py`. §6 (APA insertion) is the independent derivation, and I verified it symbolically (§3 below).

## 2. Polynomial-time claim

I read signed.py and my own re-implementation line by line. **Neither enumerates partitions, types or genomes anywhere.** The data structures are:
- W_m(e) on the C(m+2,2) triples e (O(m²) cells) with a constant number of operations per cell, using prefix sums in theirs and an O(m) inner sum in mine.
- F_m^{(h)}: polynomials in the mark exponents, at most m+1 terms univariate and at most (m+1)³ for the joint case. Each F_m^{(h)} is built from m shifted copies.
- (11): O(n²) pairs (a,b) at fixed c, each one convolution, then one more convolution with F_c^{(-2)}.

The operation counts in §5 are right: O(n^{2+2d}) integer operations, with d=1 for the rows and d=3 for the joint output. Schoolbook convolution of two size-N^d arrays costs N^{2d}, and they account for that correctly.

Bit sizes. I re-derived the row bound for (10). The local multipliers sum to ≤ 2Σe_i², and each of the three pairs contributes ≤ 2·2m·m. The total is ≤ 14m², inside their 32m². So |W_m| ≤ 32^{m−1}(m!)², ‖F_m‖₁ ≤ 2^m m!, and every numerator is ≤ C(n+2,2)·32^{n−1}(n!)²·2^n n!, which is O(n log n) bits. Measured:

| n | their `signed.py n` wall time (1 core, both rows) | ratio vs n/2 | last output line (chars) |
|---|---|---|---|
| 64 | 0.24 s | – | 1,406 |
| 128 | 3.86 s | ×15.8 | 6,541 |
| 256 | 159.6 s | ×41 | 28,675 |

The ratios correspond to local exponents of about 4.0 and 5.4. That matches O(n^4) big-integer operations whose operands grow from about 10^3 to 10^4 bits, which takes multiplication out of the small-int regime. The output size grows like n·(n log n) digits. Their n=64 output is identical to base/.

The wall-clock growth is consistent with the claimed O(n^4) operations on O(n log n)-bit integers.  An exponential or partition-based method would already be infeasible at 128, since p(128) ≈ 4·10^9 and p(256) ≈ 4·10^14.

## 3. The proof (contraction / "zonal" step)

The grind did **not** use the zonal/Pieri route in TARGET.md. It says so openly. It replaces that route with a degree-lowering operator T that, on products of R_j, carries out every KV contraction at once, weighted by part size. I checked the chain:

- **(1) double count.** I re-derived it. The number of G of type p is n!/∏(j!)^{m_j}m_j!·∏L_j^{m_j} = 2^{n−ℓ}n!/z_p. Counting pairs (G,J) both ways and using L_n = 2^{n−1}(n−1)! gives C(p) = 2n·D(p)/(2^ℓ z_p). It is correct. The per-type literal check through n=7 also confirms it.
- **(4), (5).** `proofcheck.py` builds T straight from definition (3), quotient operators included. It confirms TR_j = j(j−1)R_{j−1} + jΣ_{a=0}^{j−1}R_aR_{j−1−a} for j ≤ 8, and the cross term 4jk·R_{j+k−1} for j,k ≤ 5. On products of R's, the first-order and quotient parts are derivations, because each numerator vanishes on the diagonal (Q(f·h) = f·Q(h) when h|_{t_i=t_k} = 0). So these two identities determine T on all products.
- **(6) induction.** TR_p = Σ over occurrences of j·(RHS of (2) for that occurrence). The a=0 and a=j−1 endpoints vanish because R_0 = 0, and the cross terms 2jk+2kj = 4jk match. Applying λ_{n−1} = 2(n−1)!·D and summing the weights Σj = n gives 2n!·D(p). The base case is λ_1R_1 = 2. Correct. It does not need the R_p to be independent.
- **(8)–(11).** The exponential formula, the factorisation K = E_1(x)E_1(y)E_{−2}(z), recurrence (9) and the multinomial assembly (11) are correct. My independent code reproduces every number.
- **§6 second derivation.** `insertion_check.py` takes independent indeterminates P_j and confirms H_1 = P_1 and m·H_{m+1} = 𝓛H_m for m = 1..5, with H from (8). (For example, H_4 = P1⁴+6P1²P2+16P1P3+5P2²+20P4, total 48.) So the normalization follows from APA insertion without going through the KV double count, as claimed.
- **§4 distances.** This is the APA projection. The base audit checked it by BFS over all matchings (signed n ≤ 5), and their verify.py goes to 6. My brute-force joint histogram plus (12) reproduces the base rows. I did not redo a BFS here.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | README.md "Two derivations of the normalization" | Low | Both derivations are correct. Only §6 is independent of the KV contraction that base/check.py also uses, though. The external exact evidence for signed rows beyond n=11 is still "agreement of recurrences", now three of them. There is still no fully independent exact method past brute force, which I took to 10 (base: 11). |
| 2 | TARGET.md vs result | Info | The suggested zonal/Pieri route was abandoned. The result does not depend on it, and README.md says so. A referee expecting a "zonal step" will find an operator identity instead. |
| 3 | §5, the "32m²" bound | Info | It is loose (14m² suffices) but valid. The bit bound is polynomial either way. |
| 4 | Lean (lean/Kernel.lean) | Unverified | I did not rebuild it. It formalises the algebra in §2 and the table conditional on the weighted recurrence, not the graph combinatorics. The claims here do not rely on it. |
| 5 | Novelty / priority | Out of scope | The prior-work file reports OpenAlex rate limiting. Re-audit novelty before publishing (novelty-gate policy). |

## Verified vs unverified

**Verified (by me):**
- Both signed rows n ≤ 64 equal base/ (128 rows).
- The joint histogram equals a literal genome count for n ≤ 10.
- (7) holds per type vs literal genomes for n ≤ 7.
- joint64.tsv is consistent with (11) at random points.
- Identities (4), (5), the induction (6), the double count (1) and the §6 insertion recurrence (m ≤ 5) all hold.
- No partition enumeration occurs. The bit-size bounds hold, and the timings show polynomial growth.

**Unverified:**
- The Lean file.
- The prior-work screen.
- The joint64 entries individually beyond (11) itself. No external oracle exists at 64.
- BFS distances beyond the base audit's range.

Binaries and the venv were deleted after the runs.
