SOUND WITH FIXES

*This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The mathematics is right: Conjecture 1 as printed is false for every odd n >= 5, formula (1) and the exact bad set are correct, and the examples satisfy every hypothesis of the source. All fixes below are wording, scope or one missing assumption. None changes a number.

## 1. The source (arXiv:1808.00595v2, fetched once and read)

* Conjecture 1 (p. 17) is quoted exactly: "For n odd, system (2) is stable at EC if and only if D2n−1 > 0."
* The setting matches. Hurwitz matrix h_ij = a_{2i-j} (Def. 2.8); D_i = det H_i for the characteristic polynomial of the Jacobian at E_C (Thm 8); 2n equations, so D_{2n-1} is the last but one. For odd n the signed product K is negative and the polynomial is prod(z + rates) + |K|.
* Hypotheses: a_i satisfies (A1)-(A4), d and k satisfy (D1)-(D3), and (A6) gives a unique E_C for odd n. (A5) and (D4) are used only for even n. The examples have linear d and k, so (A6) holds. System (1) is r' = alpha f(p) - r, p' = beta r - beta p, f = (1-delta)/(1+x^h) + delta, as used here. The source prints no range for alpha, beta, delta, h beyond their meaning; 0 < delta < 1 in the family is safe. The n = 5 pocket example has delta = 0 (see fix 3).
* Readings. The statement is about one system at its own E_C, and it fails there. It fails also if restricted to system (1), to identical genes, or to positive leak, and if "stable" is read as nonlinear stability (the examples have eigenvalues with positive real part).
  One weaker reading survives: if D_{2n-1} > 0 at EVERY point of a connected family of systems that contains one stable member, then all members are stable (the count of unstable roots can change only where D_{2n-1} = 0). This is what the authors' bifurcation evidence really supports. Worth one sentence (fix 8).
* The warning is real, and is reported fairly but loosely. The authors say their evidence does not prove the conjecture "because there could be a point in parameter space where EC is unstable but nevertheless D2n−1 > 0." (fix 5)
* The source says all rates are positive "by assumption (D3)". That is not quite so: a strictly increasing C^1 function can have derivative 0 at a point. The note assumes positive rates silently (fix 2).

## 2. Proofs, redone by hand

* Prop. 1: correct. N even is used for prod_k(z_i+z_k) = P(-z_i) and for the sign of (-2 sigma)^N. Repeated roots do no harm (products with multiplicity). P(0) > 0 allows the division. The odd part of Q has exactly the 2n-1 zeros 0, ±i w_l. Two polynomials in K with equal squares differ by a constant sign; K = 0 fixes it.
  For even n it holds for P = Q + K, but the even ring has P = Q - K (fix 1).
* Prop. 2: correct. No root at 0 (P(0) > 0); none from infinity (P is monic of fixed degree, so roots stay bounded for bounded K); each axis root is simple; velocity 1/(KT) has positive real part.
* Theorem: correct at and between thresholds, including n = 1 and n = 3 (empty set), n = 1 mod 4 (last interval unbounded) and n = 3 mod 4 (bounded). "Endpoint" must mean finite endpoint (fix 4).
* Corollary 1: every inequality holds for all odd n >= 5 (steady state, slope, tan 54° < 7/5, 5 pi/2 > 7.8, and 5 pi/2n < pi/2 for n >= 7).
* Corollary 2: Jensen is applied correctly (angles sum to 3 pi, each in (0, pi/2), log sec convex); best possible at equal rates; h <= 2 is right, also with leak, unequal genes and scaled p; h = 3 example correct (4 = 260/65, slope -192/65). The bound is undefined for n = 3 (fix 6).
* Realisation remark: correct; K covers (0, (h/2)^n prod x_i y_i].

## 3. Programs

* `own.py` (mine) starts from right-hand sides of system (2) with NONLINEAR laws (Hill with leak; linear, saturating and quadratic degradation and translation), random rational steady states. Jacobian by exact dual numbers, characteristic polynomial by exact interpolation, all Hurwitz determinants exact, unstable roots by an exact Cauchy index and again by numerical roots. n = 3, 4, ..., 13: 250 systems. Formula (1), the root count, the bad set and Corollary 2 agreed every time (formula to 25 digits, thresholds numerical); the test was wrong in 20 odd-n systems, all where predicted. For even n I used formula (1) with K replaced by -K, and confirmed the source's Theorem 6.
* `fam.py`: D_1..D_10 for n = 5 match; h = 3 example and the family for n = 5, 7, ..., 21 confirmed, four unstable roots each. A direct integration of the n = 5 system near the all-ones point goes to a sustained oscillation (p_1 between 0.045 and 1.993).
* `checks/check.py` reran with output identical to `checks/check.log`. Three altered copies were rejected (h = 6 -> 5; 49 -> 50 in alpha; sign in the formula). `-O` is refused by check.py. find.py passes.

## 4. Lean

`lean/Repressilator5.lean` compiles (27 s, under 6 GB), no sorry, no native_decide; axioms propext, Classical.choice, Quot.sound. Changing the exponent 6 to 5 breaks it.
It proves, for the n = 5 field in the order r1, p1, ..., r5, p5: the all-ones point is a zero of the field; J is its Fréchet derivative there; the 9 x 9 matrix with entries coeff of x^(10-(2i-j)) of J.charpoly has positive determinant; J.charpoly has a complex root with positive real part. I checked the cyclic index (gene 1 is repressed by protein 5) and the matrix layout against Def. 2.8. The theorem has no hypotheses, so nothing is vacuous. It does not state uniqueness of the steady state, D_9 = 3.05e16, or the general theorem; RESULT.md does not claim that it does.

## 5. Novelty

Eight requests (4 Crossref, 4 Europe PMC). One was wasted: I used a wrong article number for the citation list, then repeated it correctly. Europe PMC lists three papers citing the source; by title none concerns the conjecture. No title found suggests formula (1), the bad set, or a refutation. One Crossref title is near enough to deserve a look and I did not open it: Aybar, "Breakdown of Diagonal-Product Reduction in Hopf Bifurcations of Cyclic Phosphorylation Networks", doi:10.1142/s0218127427500805.
I read the full text of Page and Perez-Carrasco at Europe PMC (formulas are missing there). The credits are right: arbitrary rates, smallest crossing, count of crossings equal to count of unstable pairs, "every crossing of eigenvalues takes place from negative to positive real part", equal-rate threshold sec^N(pi/N).
Formula (1) is a few lines from Orlando's formula; treat it as possibly known. The note already says so.

## 6. Required fixes (old text -> new text)

1. RESULT.md, item 2
   old: **Formula**, for any positive rates: D_{2n-1}
   new: **Formula**, for n odd and any positive rates: D_{2n-1}
   proof.md, Prop. 1
   old: For n odd or even and all K >= 0,
   new: Let P = Q + K. For n odd or even and all K >= 0 (for even n the ring itself has P = Q - K, so only odd n concerns us here),

2. proof.md, section 1
   old: Let a_1, ..., a_{2n} > 0 be the 2n degradation rates at E_C (the derivatives of the d's). Let K > 0 be
   new: Let a_1, ..., a_{2n} be the 2n degradation rates at E_C (the derivatives of the d's). We assume that they are positive, as [TSW] do; strict monotonicity alone would allow a zero derivative. Let K >= 0 be
   and after "(... which is negative for odd n.)" add: If K = 0 all eigenvalues are negative and the test is right, so let K > 0.

3. proof.md, end of section 2
   old: This is also an instance of the older system (1) of Müller et al. (alpha = 2, beta = 1, delta = 0, h = 6), so the conjecture fails there too.
   new: This is also system (1) of [TSW], due to Müller et al., with alpha = 2, beta = 1, h = 6 and no leak (delta = 0). Corollary 1 gives an example with positive leak (n = 5: delta = 1/149), so the conjecture fails there too.

4. RESULT.md, item 3
   old: At the endpoints D_{2n-1} = 0
   new: At the finite endpoints D_{2n-1} = 0
   proof.md, Theorem
   old: At every endpoint D_{2n-1} = 0
   new: At every finite endpoint D_{2n-1} = 0

5. RESULT.md, second paragraph
   old: The authors themselves warn, right after the conjecture, that the steady state might be unstable with D_{2n-1} > 0.
   new: The authors themselves say, right after the conjecture, that their evidence does not prove it, "because there could be a point in parameter space where EC is unstable but nevertheless D2n−1 > 0."

6. proof.md, Corollary 2
   old: Let L = K/(a_1...a_{2n}). If L <= sec^{2n}(3 pi/2n), the test is right for all rates. The constant is best possible for odd n >= 5.
   new: Let n >= 5 be odd and L = K/(a_1...a_{2n}). If L <= sec^{2n}(3 pi/2n), the test is right, whatever the rates. The constant is best possible for each such n.

7. Titles claim more than is proved: only D_{2n-1} is shown to fail, not every single determinant.
   RESULT.md
   old: # Result: one determinant is not enough to test a repressilator ring
   new: # Result: the determinant D_{2n-1} alone does not test stability of a repressilator ring
   proof.md
   old: # One Hurwitz determinant does not decide stability of a repressilator ring with 5 or more genes
   new: # The Hurwitz determinant D_{2n-1} alone does not decide stability of a repressilator ring with an odd number n >= 5 of genes
   (The old titles become true if Proposition A of extension.md is added. Then keep them, with "odd".)

8. RESULT.md, after "(The error is always in one direction ...)", item 4, add:
   What does survive: if D_{2n-1} > 0 at every point of a connected family of such rings that contains a stable one, then every ring in the family is stable.

9. RESULT.md, Weakest points
   old: We rely on the prior-work notes for the finding that nobody has stated the conjecture is false.
   new: the prior-work notes and one referee search found nobody stating that the conjecture is false; that is not proof that nobody has.

10. If extension.md is accepted, CONJECTURES.md item 1 is answered.
   old: Question: for each odd n >= 7, is there such an example?
   new: There is such an example for every odd n >= 7 (see the extension).

Optional: for n = 7 the test already fails at Hill coefficient 2: a(p) = 30/(1 + p^2), all other constants 1, steady state r = p = 3. Exact signs of D_1..D_14 are ++++++++++--++ and four roots are unstable.

## 7. Not checked

The journal version of the source; the electronic supplement of Page and Perez-Carrasco; Müller et al. 2006 (their range for delta); Strelkowa-Barahona, Thron, Tyson-Othmer and Kinkhabwala (credits taken from the prior-work notes); textbooks on Orlando's formula; delay and ring-oscillator literature beyond titles.
No request was refused.
