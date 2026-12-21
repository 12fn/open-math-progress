# Referee audit: length-99 codes over local dimension 8 (k = 92, 90, 87, 85, plus 83)

**Verdict: SOUND WITH GAPS.** The mathematics holds. The constructions are correct and I re-verified the distances exhaustively. The upper bounds hold for arbitrary quantum codes. The gaps concern the claim's relation to Grassl's table. I could not check those offline, and one of them, the code class the table counts, could change how this result may be described.

Auditor: Opus (adversarial referee), 2026-12-20. Everything below comes from my own code in this folder:

- `build.py` (my own GF(128) exp/log arithmetic, checked against shift-and-add multiplication on all 128² pairs)
- `dfs.c` (exhaustive column-independence search)
- `run_all.sh`, with output in `dist_run.log`

None of it imports the sweep's code. It reads only the data files `orbits.txt` and `words.txt`. I also replayed the authors' own `check.py` and `binary.py`, which both pass.

## 1. Constructions: verified independently

The construction works as follows. K = GF(2)[T]/(T⁷+T+1). The 99 sites are x = 0 plus 14 Frobenius orbits of 7. The local symplectic space at a site is K/F₂, carrying the form B_x(v,w) = Tr(a_x(vw²+v²w) + b_x(vw⁴+v⁴w)). Checks are evaluations of uX^j, ordered by degree and then by bit.

Checks I ran myself:

- **Sites and local forms.** There are 99 distinct x and the orbits are closed under simultaneous squaring. At every site, B_x is alternating with radical exactly {0,1}, and its Gram matrix on the quotient basis T¹..T⁶ has rank 6, so it is nondegenerate.
- **Commutation.** All 1128 pairs of the 48 checks commute under the summed trace-symplectic form Σ_x B_x. This is the correct form for binary-additive codes on 3-qubit sites. It is equivalent to the trace-symplectic form over GF(64)/GF(2).
- **Ranks.** The prefixes of 21, 27, 36, 42 and 48 rows have full rank, giving 8^99/2^m = 8^k with k = 92, 90, 87, 85 and 83.
- **Exhaustive pure distance.** C^⊥ has no nonzero word of weight below d exactly when, for every set of d−1 sites, the 6(d−1) pairing columns B_x(e_i, check_p(x)), restricted to the m rows, are independent over GF(2). I tested every such set:

| k | m | d | sets tested | dependent sets |
|---|---|---|---|---|
| 92 | 21 | 4 | all C(99,3) = 156,849 | 0 |
| 90 | 27 | 5 | all C(99,4) = 3,764,376 | 0 |
| 87 | 36 | 6 | all C(99,5) = 71,523,144 | 0 |
| 85 | 42 | 7 | all C(99,6) = 1,120,529,256 | 0 |
| 83 | 48 | 8 | all 7-sets up to the Frobenius symmetry (2,615,574,332 representatives) | 0 |
| 83 | 48 | 8 | **all C(99,7) = 14,887,031,544, no symmetry** (42 min, 3 cores) | **0** |

- **Validity of the symmetry reduction for k = 83.** I checked that the map φ: w_x ↦ (w_x)² placed at site σ(x) preserves the row space of the 48-check code and preserves the total symplectic form. Hence C^⊥ is φ-invariant and dependent supports map to dependent supports. (φ also preserves the m = 21, 27 and 42 codes but not m = 36, where t = 2 adds the non-Frobenius-stable coefficient T. I did not use the symmetry there.)
- **Negative controls.** The same program finds dependencies on (d)-sets for m = 21 and 27, which is forced by counting. For the claimed logical words it confirms that each lies in C^⊥, has weight exactly d, and lies outside the stabilizer row space (rank goes from m to m+1).

So [[99,92,4]], [[99,90,5]], [[99,87,6]], [[99,85,7]] and [[99,83,8]] are valid pure binary-additive stabilizer codes on 8-level sites. They are nested by prefix.

The paper's Vandermonde argument (proof.md §3) is also correct, and I re-derived it. From B_x(v,w) = τ(L_x(v)w) and orthogonality to every uX^j, j < r, one gets Σ_{x∈S} L_x(w_x)x^j = 0. Because ker L_x = {0,1}, Vandermonde excludes supports of size r or less. The exhaustive search confirms this independently and does not depend on that argument.

## 2. Upper bounds: valid for general (non-additive, degenerate) codes

I re-derived proof.md §5. It is Rains's argument: purity, the reduced state on S being independent of the codeword when |S| ≤ d, and averaged shadow-free identities 8^{k+2d}F(n−d+j) = 8^n 64^j F(d−j). It assumes only that the code detects all errors of weight ≤ d, where d is the claimed optimum, so it excludes distance d+1. Two cases arise:

- **k = 92, 90.** Here k + 2d = 100 > 99, which already violates the quantum Singleton bound (n − k ≥ 2(D−1) with D = d+1). That is where the upper values 4 and 5 come from.
- **k = 87, 85, 83.** Here k + 2d = 99, so distance d+1 would make the code quantum MDS. The j = 1, 2 identities force u_{h+1} = 63 and then 1 + 63(h+2) ≤ 4096 with h ≥ 91, which is false. This is the QMDS length bound, n ≤ q² + D − 2 with q = 8 (Ketkar et al. Thm 63 for stabilizer codes, Huber–Grassl for general codes). Singleton alone would allow d = 7 at k = 87, 8 at k = 85 and 9 at k = 83. So the upper values 6, 7 and 8 rely on the MDS length bound, and the bound applies to general codes as the result claims.

I checked the arithmetic (u_i ≥ 0, binomial monotonicity, 63·93 + 1 = 5860 > 4096) by hand. The argument is complete.

## 3. The table entries

The quoted strings are "3/4, 4/5, 5/6, 6/7, 6/8". I **could not re-fetch codetables.de** because of the no-network rule, so I confirm them only as transcribed in README.md and in the scout's SHORTLIST, which agree with each other and give construction dates. The upper values in the table equal the Singleton or QMDS bounds computed above, which is consistent.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | README.md "Exact question and source" and the verdict line | **Medium** | **Which code class does Grassl's q=64 table count?** These codes are binary-additive (F₂-linear) and deliberately not GF(8)-linear: the local spaces are K/F₂ with K = GF(128). If the nonbinary codetables entries (Ezerman–Grassl–Ling–Özbudak–Özkaya, 2405.15057) count F_q-additive codes, i.e. F₈-linear codes in GF(64)^n, then these codes do **not** fill those table cells. What remains true is that the maximum over *all* quantum codes is settled. The scout flagged this ("That distinction matters for any more restrictive list"), but README.md still presents the result as answering the table's gaps. Before any claim of a table improvement, confirm the table's definition of "additive". If it is F₈-linear, reword the claim as "the optimum over general 8-level codes is d, attained by an F₂-additive code; the F₈-linear question remains open". |
| 2 | README.md table of quoted bounds | Low | I could not re-verify the bound strings offline. There is internal consistency (scout and result agree, and the upper values match the bounds I derived), but there is no independent fetch. |
| 3 | proof.md §5 | Info | The proof is correct but not new. As RESULT says, it specializes the Singleton and QMDS-length bounds. |
| 4 | Novelty/priority (PRIOR.md) | Info | This is outside my mathematical brief. PRIOR admits incomplete coverage, including the closed tables of *Construction X4*. Gate any publication on a fresh table read. |

No mathematical error found. Constructions, distances, commutation, dimensions and general-code upper bounds are all confirmed.
