# SOUND WITH FIXES

*This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

*The extension it mentions is now Theorem A7 in [proof.md](../proof.md) and item 3 of [CONJECTURES.md](../CONJECTURES.md).*

No error was found in the proofs of the five conjectures. The fixes are one gap in an extra (B5), one definition, and stale text.

| Conjecture | Verdict |
|---|---|
| 1 | proved, by hand, with the sharp constant (only its decimals need a computer) |
| 2 | proved, by hand, for every n |
| 3 | proved, by hand, for every n (up to relabelling, which the paper's (17) already removes) |
| 4 | proved, by hand (161/162) |
| 5 | proved with a computer (two finite certificates, both now confirmed by independent programs) |

## 1. Fidelity (arXiv v2, abs and pdf)
- All five conjectures, (2), (3), (10), (15), (18), (28) and the shoe rule are quoted correctly. Bibliographic data match Crossref.
- Zero probabilities: (17) says p_n >= 0, so they are allowed. The proof covers them. In Lemma A2(ii) equality needs exactly n positive equal colours, so uniqueness survives.
- (18) is given only for n > 0. For n = 0 there is one distribution and D = 0. RESULT.md omits "n > 0" (Fix 2).
- Range of x: the maximiser has x > 1/(n+1) and x < 1, so it is admissible.
- Countable sets: Lemma A2 and Theorem A3 hold for infinite S and infinite complement. For shoes, infinite S is handled by finite subsets. This works literally: p(S_m) grows to S, A_m -> A, B_m -> B, and both sides of (B1) are continuous.

## 2. Socks: every step rechecked by hand
- A1: h' = -t^2/(2(1+u)). Correct. A2 (i) superadditivity, (ii) Jensen, (iii) tangent at 0: correct, including the strict cases.
- Rescaling: the race P(T_S < V) is invariant under a common time change. The extremal rates (c; 1/sqrt n, n times) normalise to p(n, c/(c+sqrt n)), with exactly n other colours. S is non-empty, so its complement never has more than n colours. This was the suspected weak point; it holds.
- Different sizes of S are all compared with the same f_n(c), so no separate comparison is needed.
- A6: derivative formula, V'' >= 0, Var >= mu^2/8, mu <= 4(M/6)^(1/4), the final constant sqrt 3 < 2, M(0) >= 2, and the sign pattern of f' are all correct, also at n = 1 (nu = 1, V'' = 0). Hence argmax over x is a single point. Step 4 gives uniqueness of p.

## 3. Shoes: every step rechecked by hand
- S1 (both cases i = 0 and i >= 1), S2 (conditioning fixes V; merging can only delay U), S4 (i) to (iii), the ranges c <= 0.49 and c >= 4, and B4: correct.
- S3 is the Sidorenko inequality for complete bipartite graphs. It is proved in the text by Jensen twice, so no outside source is needed. It needs i.i.d. samples from one law on each side; after S2, conditioning on the special positions gives that.
- S6: I rederived E1, H1, E2, H2, the factor (y^2/2)e^{y+}, the trapezoid losses, the sign of R(0)/2 = c^2/2, and the lattice count. All correct. (E1 drops a favourable +t^3/2, as the author notes.)
- The scripts implement what the proof says. shoes_boxes.py covers s from 0.0049 to 4 and eps from 0.01 to 1, edges included. c outside [0.49,4] and eps in (0,0.01] are covered elsewhere, so nothing is left at 0 or infinity. Reruns reproduce 28,489 / 25,772 boxes, 0 Arb failures, and worst margin 0.0520.

**Second implementations, not derived from the claim's scripts**
- S5: ref_s5b.cpp. C++ with IEEE directed rounding, boxes in (c, eps) instead of (s, eps), no tolerance. Certified for c in [0.49,4], eps in [0.00999,1], with 16,664 boxes.
- S6: ref_s6b.py. No hand expansion for t <= 6: second-order Taylor in eps by automatic differentiation in ball arithmetic, remainder enclosed over the whole range of eps, first-order integral in closed form. Certified for eps <= 0.01 with margin 0.2207 (3000 c-boxes), and also for eps <= 0.02 with margin 0.115, so S5 and S6 overlap. For t > 6 it uses the hand lemma; ref_tail.py bounds that tail by 4e-13 (claimed 1e-9).
- Both S6 programs use Arb through python-flint. The S5 program does not.

## 4. Constants
Recomputed from (20) and (31): 0.183200062408710606039822219 at c = 1.513994072132, and 0.199808674053132294080494323 at c = 1.562239440915. They agree with the paper's 0.1832000624087106 and 0.199808674053. All nine rows of the paper's table agree within 6e-20.

## 5. Search for violations
- Socks, formula (3): 242,098 pairs (p, S), up to 7 colours, zeros included; p, Y and X(S) - Y(S) exact, compared with f_n to 40 digits. No violation of Theorem A3. Free optimisation with 2 to 8 colours (25 starts each) always returns p(n, x_n) with the paper's value, and no other local maximum.
- Shoes, exact closed form of (28), checked against the draw-by-draw chain: 160,016 pairs (p, S) satisfy (B1) up to rounding. Free optimisation with 3 to 8 colours always returns p(n,x): 0.0669805, 0.0832111, 0.0942996, 0.1025300, 0.1089720, 0.1142033. For finite n this stays evidence, as the claim says.

## Required fixes

**Fix 1 (proof.md, B5): a missing step.** Theorem A4 uses the paper's Lemma 1, which is about socks only. "Word for word" is therefore not true for the fair-coin version.
Old:
> The proofs of A2 to A5 apply word for word:
> for every n a maximiser on n+1 colours has the form p(n,x), and the supremum is the same l*.

New:
> The paper's Lemma 1 (socks) is replaced as follows. With g(u) = 2e^{-u} - e^{-2u} and phi = -(ln g)' = 2(1-e^{-u})/(2-e^{-u}),
> Y_i/p_i^2 = int_0^oo t (phi(p_i t)/(p_i t)) prod_j g(p_j t) dt, which strictly decreases in p_i because phi(u)/u does. So X(0) > Y(0) for p(n,x)
> if x > 1/(n+1), and X(0) <= Y(0) if x <= 1/(n+1). With this, the proofs of A2 to A5 apply:
> for every n a maximiser on n+1 colours has the form p(n,x), and the supremum is the same l*. (Uniqueness of x is not claimed.)

And RESULT.md. Old:
> the same supremum holds and the maximiser has the form p(n,x) for every n (B5).

New:
> the same supremum holds and, for every n, a maximiser has the form p(n,x) (B5).

**Fix 2 (RESULT.md, definitions).** Old:
> - (18) for x in [1/(n+1), 1): p(n,x) = (x, (1-x)/n, ..., (1-x)/n), n+1 colours.

New:
> - (18) for n > 0 and x in [1/(n+1), 1): p(n,x) = (x, (1-x)/n, ..., (1-x)/n), n+1 colours. The paper does not define p(0,x); for n = 0 the only distribution is (1), with D = 0, and Conjectures 2 and 3 are read as trivially true. Zero probabilities are allowed, as in the paper's (17).

**Fix 3 (RESULT.md, Limits).** Old:
> There is no second implementation of shoes_small_eps.py.

New:
> A referee certified both computations again with independent programs: C++ with directed rounding for Lemma S5, and automatic Taylor expansion in Arb for Lemma S6 (for t > 6 it relies on the hand expansion).

**Fix 4 (proof.md, Lemma S5): the sentence is not accurate.** Old:
> The double-precision run only chooses the boxes; box edges are widened by 1e-13 to cover gaps.

New:
> The double-precision run chooses the boxes and settles the 2,717 trivial ones (one evaluation of X, tolerance 1e-9); box edges are widened by 1e-13 to cover gaps.

**Fix 5 (shoes_boxes.py, docstring): there is no Lemma S7, and the Arb pass uses the same formula.** Old:
> Double precision, with a safety allowance TOL far above the rounding error (proof.md, Lemma S7).

New:
> Double precision, with a safety allowance TOL far above the rounding error (proof.md, Lemma S5).

Old:
> 'arb' repeats the final box list in Arb ball arithmetic, scalar code, different formula"""

New:
> 'arb' repeats the final box list in Arb ball arithmetic, scalar code, same formula summed by recurrences"""

**Fix 6 (status lines).** RESULT.md old: "**Status: read by its author only.** No independent referee has seen it. Not posted anywhere." New: "**Status: checked by one independent AI referee (verdict: sound with fixes). Not peer reviewed.** Not posted anywhere."
proof.md old: "Read by its author only. Part A" New: "Checked by one independent AI referee. Part A"

**Optional (CONJECTURES.md).** Item 1: evidence now reaches 8 colours. Item 3: see [CONJECTURES.md](../CONJECTURES.md); the limit is 0.290127..., not a guess from the trend.

## Not checked
- The published journal text (only arXiv v2 was read); conjecture numbering there may differ.
- Novelty beyond Crossref (0 citations today). The arXiv search interface was refused by the fetch tool; no other search was done.
- Arb and python-flint themselves. No Lean files exist.
- The fair-coin version was checked by hand and by rerunning the author's test only.
- Whether p(n,x) is optimal for alternating shoes at finite n: open.

Programs: ref_socks.py, ref_table.py, ref_shoes.py, ref_s5b.cpp (g++ -O2 -frounding-math; argument 0.00999), ref_s6b.py (arguments 0.01 3000 300), ref_tail.py, ref_chk.py, ref_rate.py.
