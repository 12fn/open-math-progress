# Referee audit: N^-3 coefficient for independent sets on SG_d

**Verdict: SOUND.** The issues below are about presentation and scope. None of them affects the mathematics.

**Correct coefficient.** In z_{SG_d} the true coefficient of N^{-3} (with N = d+1) is **17/24**. The conjecture's (47) prints **17/48**, so it is off by a factor of 2. The residual is N^3(z - F_N) -> 17/24 - 17/48 = **17/48**. The next term is -803/(960 N^{7/2}), and the error is O(N^{-4}).

## 0. Red flag: 17/24 vs 17/48

The two numbers measure different things, and they are consistent.

| Where | Number | What it is |
|---|---|---|
| RESULT title, proof.md eq. (1), check.py "scaled" | 17/24 | The coefficient of N^{-3} in z itself. Equivalently it is the coefficient of N^{-1} in N^2 z after removing N(log N-1)+2sqrt N-log 2. The printed list 1/2, -5/12, 17/24, -803/960 runs in powers of N^{-1/2} starting at N^0. The constant is 1/2 rather than 1/2-log 2 because -log 2 was already removed. |
| (47) / F_N | 17/48 | The conjectured coefficient of N^{-3}. |
| RESULT box, check.py "residual", Lean `verdict` | 17/48 | The residual N^3(z-F_N) = 17/24 - 17/48. Because F_N already contains 17/(48N^3), "F_N + 17/(48N^3)" totals 17/(24N^3). |

I checked this by hand. N^2 z = 2 log I_N + 1 - t + t^2 - (7/8)t^3 with t = N^{-1/2}. Using (5), the coefficient of t^2 is 2b+1 = -7/24+1 = 17/24. My numerics confirm it independently (section 3 below). The data rule out 17/48 as the coefficient, since in that case N^3(z-F_N) would tend to 0, and it is about 0.314 at N=400 and 0.341 at N=4096.

## 1. Definitions and what the conjecture asserts

* **Graph.** SG_d(0) = K_N. Stage s+1 is N copies glued pairwise at corners, with V_s = (N^{s+1}+N)/2. I rebuilt this geometrically, as subdivided simplices in integer barycentric coordinates, independently of the authors' labelling. Vertex counts and independent-set counts agree (section 3).
* **z.** z is lim log(#independent sets)/V at fixed d. This is the paper's growth constant, and the proof uses this normalisation.
* **F_N.** F_N is the right side of (47) with d+1 = N. Its first four coefficients are (log N-1)/N, 2N^{-3/2}, (1/2-log 2)N^{-2} and -5/12 N^{-5/2}. The proof confirms all four, and the fifth one, 17/48, is wrong.
* **What (47) asserts.** It asserts "z ~ RHS" for large d. Read literally as ratio -> 1, it is trivially true, because the leading (log N)/N term already gives that. Read as a five-term asymptotic expansion with o(N^{-3}) error, which is the only reading where the last term matters, it is **false**: the fifth coefficient is wrong and the correct one is 17/24. So the result *refutes the fifth term and determines the correct coefficient, plus one more term*. RESULT.md says the same thing ("literal ratio equivalence true, o(N^-3) reading false"). Its headline "DONE / settled", however, undersells the fact that this is a correction to the conjecture.

## 2. Line-by-line check of proof.md

* **§1 (limit, doubling).** M_{s+1} ≤ M_s^N, so N^{-s} log M_s decreases and the limit exists. The stage-one block count with a specified k-set of occupied corners is I_{N-k}; it is a matching on the remaining labels, and I verified this in code (a_1(k) = I_{N-k}). In the two-copy closure every block has N distinct junctions and each junction lies in exactly two blocks. The bounds H_s^2 ≤ Z_s ≤ M_s^2 and H_s ≥ 2^{-N} M_s are correct. Scaling 2 log Z_s / B -> N^2 z_N is correct, since V_s/N^{s-1} -> N^2/2. **OK.**
* **§2 (comparison (4)).** The identity Z_s = I_N^B (1+r^2)^{BN/2} E prod g(D_b) holds, because p/((1-p)r^2) = 1. The upper bound is Finner's inequality for a 2-regular hypergraph of independent bits, and the iterated Cauchy–Schwarz sketch is correct. The lower bound is Jensen's inequality, with g > 0 because I_{N-k} ≥ 1. Only the marginals Bin(N,p) are needed. **OK.** One remark the authors did not make: the upper bound is r-independent and equals log Σ_k C(N,k) I_{N-k}^2 (as §5 notes). I checked (4) numerically against the exact z for N = 3..7 (section 3), and the exact value lies strictly inside the bracket in every case.
* **"Stage limit first" interchange.** There is no interchange problem. (4) holds uniformly in s at fixed N, so z_N is pinned for each N, and only then does N -> ∞. **OK.**
* **§3 (eq. (5)).** The integral representation E(1+G)^m = I_m is correct. So are the shift x = sqrt m + y, the exponent algebra, and the constant -1/4 - (1/2)log 2. The moments of N(1/2,1/2) give A_1 = 7/24. I recomputed c = A_3 - A_1A_2 + A_1^3/3 = 37/1920 exactly. The Laplace remainder argument is sketched rather than fully written (tail cut at |y| ~ u^{-1/6}, polynomial extension), but it is standard. A numerical check from exact I_m gives (log I_m - main - au - bu^2 - cu^3)/u^4 = 0.0339, 0.0374, 0.0383, 0.0387 at m = 10^2, 10^3, 5·10^3, 2·10^4. That ratio is bounded and converging, consistent with O(u^4). **OK (minor: sketch-level rigour).**
* **§4 (6)–(9).** I re-derived (6): the shift of x(log x-1)/2, of sqrt x and of a/sqrt x, minus k log r with r = t e^{-t/2}, cancels the kt/2 and (k/2)log N terms. That gives h = k^2t^2/4 + (7k/48 - k^2/8)t^3 + O((1+k)^3 t^4) uniformly for k ≤ log N. The ratio bounds sqrt m ≤ R_m ≤ 1+sqrt m and (I_N/I_{N-k})^2 ≥ (N)_k are correct, and so are P_k ≤ 1/k! (since Nr^2 = e^{-t} ≤ 1) and P_k e^{2h} ≤ 1/k!. The tails are super-polynomially small. Gap (8): EX = O(t^2) and EX^2 = O(t^4), so the gap is O(t^4) in N^2 z, which is O(N^{-4}) in z. Moments: μ = 1 - t + O(t^2) and ED^2 = μ + (1-1/N)μ^2 = 2 - 3t + O(t^2). Then 2Eh = t^2 - (41/24)t^3, N log(1+r^2) = 1 - t + (5/6)t^3, and the total is -7/8 t^3. The final coefficients are 1/2-log 2, -5/12, 17/24 and 37/960 - 840/960 = -803/960. **All verified.**
* **§5–§6.** These give an alternative check and the Lean route. The arguments are consistent and I found no errors. The §6 constants (8^k, 64^k) are crude but valid.
* **§7.** My own bracket at N=4096 is [0.341296, 0.341354]. It lies inside their certified [0.340937, 0.341355]. Their lower end is looser because they use the fixed r = 127/8192.
* **§8 (B_N split).** The numbers N^3(B_N - F_N) are -0.1122, -0.1336, -0.1396 and -0.1430 at N = 10^2, 10^3, 4096 and 2·10^4. They are approaching -7/48 = -0.1458 at the expected t-rate. **OK.**

## 3. Independent computation (audit-opus/*.py)

* `brute.py` builds SG_d(m) geometrically and counts independent sets by branch-and-component brute force. It compares the result to my own exact stage recursion, a_{m+1}(k) = Σ over all labelled junction graphs J on N vertices of Π_i a_m(deg_J(i) + [i ≤ k]). The two agree exactly for d=2, m=0..3 (4, 14, 440, 14115134), for d=3, m=0..2 (5, 43, 111683), and for d=4, m=0..2 (6, 142, 262722870).
* `smallN.py` computes the exact z_N from that recursion (stages to 10, convergence geometric with ratio 1/N) for N = 3..7. The values are z ≈ 0.38431, 0.32860, 0.289166, 0.260195 and 0.237357. Each lies inside the (4) bracket: for example, at N=7 the bracket is [0.2373373, 0.2373803].
* **Limitation.** Running the exact stage recursion for N = 10..400, as requested, is infeasible. It sums over 2^{N(N-1)/2} junction graphs with degree-dependent weights, so N=8 already needs 2^28 graphs per state per stage. For N = 10..400 plus 600, 1000, 2000 and 4096, `largeN.py` therefore uses the (4) sandwich, which I checked mathematically and numerically above. It takes the lower bound maximised over r by golden section and the exact r-free upper bound, with 45-digit decimals and exact big-integer I_m. The bracket on N^3(z - F_N) has half-width of about 0.11/N, so this is a rigorous-quality enclosure and not a heuristic.
* `fit.py` fits the bracket midpoints with c0 + c1 t + ... in t = N^{-1/2}.
  * For N ≥ 60 at degree 4: c0 = 0.354166 against 17/48 = 0.3541667, and c1 = -0.83636 against -803/960 = -0.836458.
  * Fitting the lower or upper bracket ends separately gives the same c0 and c1 to 4–5 digits.
  * After removing both terms, N·(remainder) runs from 0.82 to 0.94 for N = 50..4096. That is consistent with an O(N^{-4}) next term in z with a coefficient of roughly 0.95 ± 0.12; the bracket does not pin it down, as ESCALATION.md says.

## 4. Claims vs proof; Lean

* The re-run checkers, copied into audit-opus/rerun, all pass: derive==certificate, check.py PASS, enclose==interval, verify_interval PASS, and the mutation test rejects all 36 single-entry changes plus the coordinated and missing-field changes.
* The Lean copy in audit-opus/leanbuild builds with exit 0. Every endpoint depends only on propext, Classical.choice and Quot.sound, and the grep found no sorry, axiom or similar.
* **Lean scope.** The Lean development is conditional. `Represents z` says z is the entropy of an abstract `Model` (counts M_s, a 2-regular junction list, and the glue inequalities). `scalar A` is a |2 log I_n - approx| ≤ A n^{-3/2} estimate about involution numbers. It does **not** construct the gasket, prove the matching bijection or prove the Laplace expansion. Given those inputs, it proves (4), the junction limits, N^3(z - formula q) -> 17/24 - q for every q, and the ratio limit. The -803/960 term and the O(N^{-4}) error are paper-only. RESULT.md and faithfulness.md state all of this accurately.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md title vs boxed formula | Low–Medium (presentation) | The title says "coefficient 17/24" while the box shows "F_N + 17/(48N^3)". The two are consistent, but they read as contradictory. The box should show the full expansion with +17/(24N^3), as proof.md (1) does, and then state the residual 17/48 separately. |
| 2 | RESULT.md "Exact statement settled" / "DONE" | Low | The outcome is a **refutation of the fifth coefficient** (it should be 17/24, not 17/48) plus one new term. The literal "~" reading is trivial from the leading term alone. The framing should lead with the refutation. |
| 3 | RESULT.md "It is the additional test requested in item 3" | Low | This refers to the internal scout shortlist and means nothing to an outside reader. Rephrase or drop it. |
| 4 | proof.md §3 | Low | The Laplace remainder bounds are sketched rather than fully written. They are standard and confirmed numerically (remainder/u^4 -> about 0.039). |
| 5 | proof.md §4, the phrase "|h(k)| ≤ Ck(1+log N)" | Negligible | The constant should be made explicit, but this follows immediately from the ratio bounds and does not matter. |
| 6 | Lean | Info | Conditional on the graph model and the scalar estimate. It covers only the N^{-3} residual and the ratio, and RESULT.md discloses this honestly. |

There are no mathematical errors. 17/24 (residual 17/48) and -803/960 are both confirmed by an independent derivation and by independent numerics.
