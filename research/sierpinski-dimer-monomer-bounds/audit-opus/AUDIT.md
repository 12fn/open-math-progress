# Referee audit (Opus): Chang–Chen Conjecture VI.1, eq. (6.1), d = 2..11

**Verdict: SOUND** (minor presentational issues only; none affects the theorem).

The claim, the definitions and the recursion match the paper. The proof checks line by line,
including strictness and every m >= 1. My own independent code reproduces the
paper's printed tables, brute-force graph counts and the certificate, and confirms both strict
inequalities, monotonicity, convergence and the gap bound numerically for d = 2,3,4,5,8,11 and m = 1..8.
The Lean development rebuilds cleanly from a copy, with axioms limited to propext, Classical.choice and Quot.sound.

## 1. Conventions against the paper (local copy `scouts/J-statphys/papers/0702071.txt`)

| Item | Paper | proof.md | Match |
|---|---|---|---|
| SG_d(0) | K_{d+1}; stage n+1 = d+1 copies, pairwise sharing one outmost vertex (§II) | same gluing, E = C(N,2) identifications | yes |
| v(SG_d(n)) | (d+1)/2 [(d+1)^n + 1], eq. (2.3) | V_n = N(N^n+1)/2 | yes (also asserted in my `brute.py`) |
| f_d | all outmost vertices monomers (Def. III.1(b), V.1(b)) | v(0) | yes |
| alpha_d | (all but one outmost vertex monomers) / (all monomers), Conj. VI.1 | v(1)/v(0) | yes |
| gamma_d | (all outmost vertices dimers) / (all but one dimers), Conj. VI.1 | v(N)/v(N-1) | yes |
| z | lim ln N_DM / v(G), eq. (2.1) | lim log M_n / V_n | yes |
| m range | (6.1) is silent; (3.23) and (5.4) say "m a positive integer" | m >= 1 | yes (m = 0 is undefined anyway: gamma(0) = P(N)/0 or 0/0) |
| (6.1) form | (2 ln f + (d+1) ln(1+2gamma))/(d+1)^{m+1} | identical | yes. Also consistent with (3.23), (5.2) and (5.4) after rescaling |

The specified-subset convention (no binomial factor) is correct, since the paper's g, h, ... are per-configuration counts with
multiplicities C(N,k) in M (eq. (3.1), (5.1)). It is confirmed numerically: my rows equal Table VII (d=3, n=1,2,3) and
Table IX (d=4, n=1,2) exactly. My z values match Prop. III.1 (z_2 = 0.656294236916...) and Prop. V.2 (z_4 = 0.876779402949...).

## 2. Proof, line by line

* **Gluing (2).** The bijection is correct. A junction vertex is covered from copy i, from copy j or not at all, and never from both. Copy i then sees covered
  corners = {i if i in T} ∪ {junctions whose ball went to i}. x_i <= N-1. The S_N symmetry justifies dependence on |T| only.
  The bijection is not formalised (disclosed), but I validated it by brute force (see 3).
* **Allocation inequality (3).** I checked each step:
  - The taper t^{|x_i-k|} keeps the hypotheses, because the shift ratios are multiplied by 1/t then t, so they stay nonincreasing. Letting t -> 0 gives (3) for the cut weight,
    with the cut moving under S_i. This is correct for both j != i and j = i.
  - (4) is the termwise sum of the inductive hypothesis for pairs (j,a) and (j,c) plus the equal skip term. Correct.
  - Marking: (k+1)P(k+1) = r_i(k) Σ_D P_L(k) is exact. For Q with j = i there are only k original balls in bin i, which gives
    kQ(k+1) = r_i(k)ΣQ_L(k), so the stated ">=" holds. For j != i it is an equality. Correct.
  - The support of P is an initial interval (skip option, F > 0), so the ratio chaining is valid. The final symmetrised sum
    Σ_{k<t}(r(k)-r(t))[Q(t)P(k)-Q(k)P(t)] >= 0 is correct, and the four sums are identified correctly.
  - Strictness (i = j): Q(0) = 0, P(0) > 0, Q(1) = r(0)P(0). Correct. Strictness (i != j): the e = i term vanishes at k = 0, while
    the e = j term is the strict self-comparison of the system with destination i forbidden. Correct.
* **Signatures.** Log-concavity and strict log-concavity propagate, and strictness needs only the first minor. The ratios are weighted averages lying strictly in
  (gamma, alpha), so alpha_n strictly decreases and gamma_n strictly increases. The geometric-row identity a^N(1+2r)^E r^{|T|} and order preservation
  give A(f,gamma) <= f' <= A(f,alpha). Correct.
* **Entropy.** H_{m+1}(A(a,r),r) = H_m(a,r) is correct (2E + N = N^2). Strict monotonicity of L and U follows. The gap is <= N^{-m}·const -> 0. Identification with z
  via M_n <= f_n(1+alpha_1)^N and 2V_n/N^{n+1} -> 1 is correct. **Every m >= 1 is covered**, with no small-m exception: the base is
  stage 1 itself, and L_m < L_{m+1} <= z holds from m = 1.
* **Gap rate.** E(R_i - c)(R_j - c) >= 0 gives b^2 - E R_iR_j <= (b-c)^2. Choosing the nearer endpoint gives (alpha-gamma)^2/4. With gamma' >= gamma this yields q' <= q^2,
  and log(1+x) <= x gives the final 4q_m/(dN^m). Correct, given q_1 <= 1/4, which my code checks directly.
* **Where d <= 11 bites.** Only in the stage-one certificate (strict log-concavity of v_1 and q_1 <= 1/4). Everything else is
  uniform in N >= 3. The cut-off is a **computational choice, not a mathematical barrier**. My code finds stage-one strict
  log-concavity and q_1 <= 1/4 also hold for d = 12, 13, 14 (`out_beyond.txt`). So the same proof gives (6.1) for d <= 14 as well.
  This is unclaimed but true, and the result is conservative here.

## 3. Independent computation (`audit-opus/`, standard library only)

* `recur.py`: my own implementation of (2) by bin elimination with explicit (s,u) group multiplicities. This differs from check.py's
  subset loop and C(p,t) local table, and from generate.py's tournaments. It is generic over int or Decimal.
* `brute.py`: builds SG_d(n) as an explicit graph (union-find gluing), asserts the vertex and edge counts (2.2)–(2.3), exhaustively enumerates
  matchings and tabulates by corner pattern. It confirms the |T|-symmetry and equality with recur for
  d=2 n=1 [4,4,3,2], d=2 n=2 [1584,1352,1148,970] (total 10054), d=3 n=1 [51,57,62,60,54], and d=4 n=1. It then reproduces paper Tables VII (n=2,3) and IX (n=2).
* `graphdp.py`: memoised graph-level count of SG_d(1) by covered corners. It agrees with recur and certificate.json for d = 2..7.
  `timing.py`: recur equals certificate.json for all d = 2..11.
* `bounds.py`: exact integer rows for small m, giving exact strict LC and exact L_m < L_{m+1}, U_{m+1} < U_m via exponentiated
  rational comparison, for m <= 3 (d=2,3,4,8; d=2,3,5 also exact strict LC at m=4), and m <= 2 at d=5 (5000-digit rerun) and d=11. It then runs a Decimal pipeline for m = 1..8: 3000 digits for d=2,3,4,5,8, 5000 digits for d=5, and 1000 digits for d=11. The smallest quantity tested at d=11 is about 1e-423, far above the 1e-1000 resolution. A 1400-digit d=11 cross-check agreed through m=4 and was then stopped for time.
  For every d in {2,3,4,5,8,11} and m in 1..8, I found: L_m < U_m, L_m < L_{m+1}, U_{m+1} < U_m, positivity, strict LC, and
  U_m - L_m <= 4/(d N^m) (1/4)^{2^{m-1}}. Outputs: `out_small.txt`, `out_large.txt`, `out_d11_p1000.txt` (plus partial `out_d11_p1400.txt`). An exact-to-stage-3 d=11 attempt timed out (pure Python), so stage-3 exactness at d=11 rests on the proof plus the Decimal check.

| d | L_1 | U_1 | U_8 - L_8 | z (to 22 digits) |
|---|---|---|---|---|
| 2 | 0.59049803 | 0.67426951 | 2.2e-214 | 0.6562942369163934558411 |
| 3 | 0.74888306 | 0.78500816 | 5.6e-272 | 0.7811514674118836962155 |
| 4 | 0.85622039 | 0.87946047 | 2.6e-309 | 0.8767794029497945244247 |
| 5 | 0.94281081 | 0.95676707 | 5.9e-335 | 0.9548156406775928102482 |
| 8 | 1.12472600 | 1.12984117 | 1.2e-387 | 1.1289761842770736465142 |
| 11 | 1.25150521 | 1.25417903 | 6.5e-423 | 1.2536876083703473509612 |

The gaps square at each stage, as the rate predicts, and the observed gaps are far below the proved bound.

## 4. Lean

I copied lean/*.lean into `audit-opus/leanbuild/` and rebuilt it there (`leanbuild.sh`, log `leanbuild.log`, about 53 s). All 8 modules compile.
`Gasket.chang_chen` and `Gasket.quantitative` depend only on [propext, Classical.choice, Quot.sound]. There is no sorry, native_decide or
extern. `glue` is literally (2) (`weight v T = ∏ v(x_i + [i∈T])` over `pairs N`). `lower` and `upper` are (6.1) with paper m = n+1. The statement is
an existential z equal to the limit of log total / (N/2 (N^{n+1}+1)) for the *Lean-defined* recursion. The bridge to graph matchings is on
paper only (disclosed in faithfulness.md). My brute force and the table reproductions independently close that bridge for small cases, and the proof
of (2) is elementary.

## 5. Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md title / "does not settle d >= 12" | Minor (understatement) | The d <= 11 limit is just the certificate range. Stage-one strict LC and q_1 <= 1/4 hold for d = 12..14 (my computation), so the same proof covers d <= 14 immediately. "Does not settle d >= 12" is accurate as a statement of what is certified, but the d <= 11 cut-off should not be read as where the method fails. |
| 2 | lean/faithfulness.md; RESULT "Formalization boundary" | Minor (disclosed) | The graph-to-recursion bijection (2) and the packed-integer interpretation are paper proofs, not Lean. They are correct and independently validated here. Fine as disclosed, but "Lean verified" claims must keep that caveat. |
| 3 | RESULT.md "independent standalone check.py" | Minor | check.py and the Lean Packed code use the same clique-elimination identity (faithfulness.md admits this). Only generate.py (tournaments) is method-independent. My recur.py and brute-force code give a further independent confirmation. |
| 4 | proof.md, Allocation proof, "(k+1)Q(k+1) >= ..." | Cosmetic | The inequality is correct, but the text does not say why: for j = i only k original balls sit in bin i. One sentence would help a human referee. |
| 5 | scout/SHORTLIST.md probe (stage-one vector (76,26,10,4,2,1,1); "d=5 stage-three bounds 0.26019...") | Cosmetic, not part of result | The scout used a different/incorrect convention (those are matching counts of K_6..K_0; the true z_5 ≈ 0.95482). This does not enter RESULT/proof, but those numbers should not be quoted anywhere. |
| 6 | RESULT.md "Earlier work" | Note | The priority search is self-described as incomplete. This is fine per the novelty policy, and the authors should be emailed before any paper. |

No error was found in the mathematics, the conventions or the data. RESULT.md claims exactly what is proved: strict (6.1) for all
m >= 1 and 2 <= d <= 11, the existence of z, strict monotonicity and the explicit double-exponential gap bound, with the formalisation boundary stated.
