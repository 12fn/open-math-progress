SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

# Audit: limiting root-degree shares of rooted Greg trees (first draft of the proof)

Source read: ACL W17-3402, pp. 11-20. Status: **proved**. I also **proved the finite statement** the author left open: R_2(m) < e^{-1/2} for every m >= 2 (section 4). It should replace the "Not proved" paragraph.

## 1. Fidelity

- p. 13: a rooted Greg tree has a distinguished root, m labelled vertices and any number of unlabelled vertices, each unlabelled vertex with outdegree at least 2. m counts labelled vertices only. Same as in the proof.
- p. 15: R_2(m) = g_2(m) / sum_k g_k(m). Table 2 lists the single tree for m = 1 under k = 1 although its root has degree 0. Harmless; say "m >= 2".
- p. 17, exact quote: "we think it is a very safe conjecture that R2 (m) converges to below 0.607, as m tends toward infinity". The conclusion speaks of an asymptotic probability "of above (and close to) 0.606". The limit 0.606530... fits both.
- My own enumeration from the definition (all trees generated as nested sets, m <= 6) gives totals 1, 3, 22, 262, 4336, 91984 and every entry of Table 2 for m <= 6. Flight's recurrence plus the convolution gives g_2 = 1, 12, 151, 2545, 54466, 1417318, 43472780, 1536228588, 61466251616 for m = 2 to 10, all as in Table 2. The paper identifies the totals with OEIS A005264 and the k = 2 column with A286432. OEIS itself could not be opened (robots.txt), so the comparison is with the paper's table.

## 2. Generating function and limits: correct

- G = x e^G + e^G - 1 - G and T_1 = xG, T_k = (1+x) G^k/k! are right (root labelled, or unlabelled with at least two children).
- Smooth implicit-function schema: Phi(x,w) = x e^w + e^w - 1 - w is entire, Phi(0,0) = 0, the coefficient of w alone is 0, all coefficients are nonnegative, it is nonlinear in w, and (r, 1/2) solves the characteristic system. The hypotheses hold. Aperiodicity holds.
- **Simpler and stronger:** G has the closed form G(x) = -1/2 - W_0(-(1+x)/(2 sqrt e)), W_0 the principal Lambert function. W_0 is analytic on C minus (-inf, -1/e], so G is analytic on C minus [r, inf), r = 2e^{-1/2} - 1. Uniqueness of the dominant singularity and the domain needed for transfer are then immediate, with no theorem to quote.
- Transfer for fixed k: T_k is a polynomial in x and G, so it has the same kind of singularity with the stated coefficient. Correct. The limits sum to r + (1+r)(e^{1/2} - 1) = 1, so they form a probability distribution and no mass escapes.
- Numbers 0.213061, 0.606530, 0.297442, 0.770747 confirmed. The values at m = 10, 20, 100, 200 agree with the paper.

## 3. Required fixes

1. Replace the "Not proved" paragraph by the theorem in section 4.
2. Say "m >= 2" and note the m = 1 convention.
3. Use the Lambert form, or keep the schema and cite Flajolet-Sedgewick Theorem VII.3 with its hypotheses checked as above.
4. Credit: generating function and total asymptotics are known (OEIS A005264, per the novelty audit); the paper itself has the analogous limit for ordinary labelled trees.

## 4. New theorem: the bound for every m

> **Theorem.** For every m >= 2, R_2(m) < e^{-1/2} = 0.60653..., hence R_2(m) < 0.607.
>
> **Proof.** Let a_m = [x^m]G, b_m = [x^m]G^2, r = 2e^{-1/2} - 1 and q_m = a_{m-1}/a_m. (q_m is also the share of trees with root degree 1.)
>
> *Step 1, an exact recursion.* Differentiating x = (1+2G)e^{-G} - 1 gives (1+x)(1-2G)G' = 1 + 2G, that is, (1+x)(G' - (G^2)') = 1 + 2G. The coefficient of x^{m-1}, m >= 2, gives m b_m + (m-1) b_{m-1} = m a_m + (m-3) a_{m-1}. Since R_2(m) = (b_m + b_{m-1})/(2 a_m),
>
> R_2(m) = 1/2 + ((m-3)/(2m)) q_m + b_{m-1}/(2m a_m).
>
> For m >= 3, b_{m-1} <= b_{m-1} + b_{m-2} = 2 a_{m-1} R_2(m-1), so
>
> (1) R_2(m) <= 1/2 + q_m (m - 3 + 2 R_2(m-1))/(2m).
>
> *Step 2, an integral for a_m.* G(x) = -1/2 - W_0(-(1+x)/(2 sqrt e)) is analytic off [r, inf), continuous up to the cut, and grows only logarithmically. Shrinking Cauchy's contour onto the cut gives, for m >= 1, a_m = (1/pi) int_r^inf Im G(x+i0) x^{-m-1} dx. On the lower side of its cut W_0 = -h cot h - ih with 0 < h < pi, which gives Im G(x+i0) = h and
> 1 + x = (1+r) e^{l(h)}, where l(h) = log(h/sin h) + 1 - h cot h.
> Put s = log(x/r). As h runs from 0 to pi, s increases from 0 to infinity. With sigma(s) = h/pi,
>
> a_m = r^{-m} A(m), A(m) = int_0^inf e^{-ms} sigma(s) ds.
>
> *Step 3, sigma grows slowly.* Claim: s sigma'(s)/sigma(s) <= (1+s)/2. The power series of l has only even powers h^{2j}, j >= 1, with nonnegative coefficients, so h l'(h) >= 2 l(h). Let k = (1+r)/r and E = e^s = x/r = 1 + k(e^l - 1). Then
> h s'(h) = k e^l h l'(h)/E >= 2 l (E-1+k)/E, and l = log(1 + (E-1)/k) >= (E-1)/(E-1+k), using log(1+y) >= y/(1+y).
> So h s'(h) >= 2(1 - e^{-s}). Finally s sigma'/sigma = s/(h s'(h)) <= s/(2(1-e^{-s})) <= (1+s)/2, the last step because (1+s)e^{-s} <= 1.
>
> *Step 4, a bound for q_m.* Let t >= 1. Integrating by parts, t int s sigma e^{-ts} ds = int (sigma + s sigma') e^{-ts} ds <= int (3/2 + s/2) sigma e^{-ts} ds. So -A'(t)/A(t) <= (3/2)/(t - 1/2). Integrating from m-1 to m, for m >= 2,
>
> (2) r <= q_m = r A(m-1)/A(m) <= r ((m - 1/2)/(m - 3/2))^{3/2}.
>
> *Step 5, induction.* For 2 <= m <= 9 the exact values g_2(m)/g(m) from Table 2 are 1/3, 12/22, 151/262, 2545/4336, 54466/91984, 1417318/2381408, 43472780/72800928 and 1536228588/2566606784, all below 0.599. Let m >= 10 and R_2(m-1) < e^{-1/2} = (1+r)/2. Put c = 2 - r = 1.78693.... By (1), R_2(m) < 1/2 + (q_m/2)(1 - c/m). By (2),
> log((q_m/r)(1 - c/m)) <= (3/2) log(1 + 1/(m - 3/2)) - c/m <= 1.5/(m - 1.5) - c/m,
> which is negative as soon as m > 1.5c/(c - 1.5) = 9.34.... So R_2(m) < (1+r)/2 = e^{-1/2}. QED

Verified by machine: the recursion against direct convolution (exact, m < 60), inequality (1) exactly for 3 <= m <= 600, both sides of (2) for m <= 600, the integral formula for m = 1, 2, 5 (30 digits), the closed form at three points, and the claim of Step 3 numerically on (0, pi) (the true constant is about 0.196 where the proof uses 1/2). R_2(m) increases for all m <= 600, and m (e^{-1/2} - R_2(m)) tends numerically to r/4 = 0.0533. I did not prove monotonicity.

(A shorter argument gives 0.607 alone: a_m is a moment sequence of a positive measure on [r, inf), so q_m decreases; (1) with R_2 <= 1 gives R_2(m) < 1/2 + q_m/2; and q_342 < 0.214. The cases m < 342 are a finite exact computation, which I ran.)

## 5. Strength

The limit alone is **routine**: a specialist would do it in an afternoon, and a page should say so. It does settle the question as asked and gives the exact constant e^{-1/2}. The bound for every m is a real if modest addition, with a proof that can be checked by hand.

## Not checked

OEIS pages; Flight 1990 and Hering 1967 themselves; Kotesovec's asymptotic formula.
