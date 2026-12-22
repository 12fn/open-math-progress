SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Both theorems are correct as stated. The one required fix is a wrong page link. I also found that the same theorem settles the first conjecture in the same section, and that the second conjecture is false. See EXTENSION.md, which is unreviewed.

## Claim A: Antal–Scheuring, third conjecture

**Wording.** Checked in arXiv v1 (p. 17) and in the author-hosted 2006 journal version. Both say: "if f1 − g1 < 0 and fN−1 − gN−1 > 0 then tfix(N) ≤ N(N−1)". The quotation is exact.

* **Definition of time.** AS Eqs. 3–4 and 10–13 count every update, including those with no change, conditional on absorption. The neutral value is therefore N(N−1), not the one-third of that for a simple walk. The author uses this convention. I solved the first-step linear system exactly for 200 random fitness tables (N = 2–9). It matches formula (1) every time, for both time and probability.
* **Selection strength.** AS has no selection parameter in this conjecture, and the proof uses none. Any positive affine fitness is covered, so Pires–Broom's 1−w+w·payoff is too.
* **Other readings.** If time counted only effective steps, the claim would be a different statement. It is not addressed, and the paper does not mean it. AS sampled payoffs from [0,1]. If b = 0 a single A cannot fixate and the time is undefined. If c = 0 the last upward step is certain among moves, and the weak bound follows by continuity. These boundary cases lie outside the author's stated positivity assumption.

**Proof, rederived line by line.**

* (1), the splitting of 1/(Nλq), and (2): correct. I also checked (2) numerically for N = 3–12.
* (3): the first term has lag r−i and weight 1/(N−i) = h(i). The second has lag i−1−a, second index r−d, and weight 1/i = 1/(a+d+1) = h(m−a). Each covers the triangle once.
* (4): all three cases are correct. The case r > 1 needs q_i ≥ q_a and then unimodality on [a+d, i+d]. The case u < 1 needs decrease from b+d onward. Both hold.
* (5): the image and inverse descriptions are correct. My own brute force confirmed bijectivity and b ≤ a ≤ j ≤ i for every lag and layer with N = 3–12, and inequality (4) on random log-concave products.
* Strictness: for lag 1, layer 1, the pair (0,m) maps to itself because a+i = m. Both the varying-ratio and constant-ratio cases are strict for N ≥ 3. Correct.
* The affine step (determinant sign from the two endpoints): correct.

**A shorter proof?** Only in the continuum limit, where the bound holds pointwise in one line (EXTENSION.md §3). The discrete summands are not individually bounded: for a nearly constant ratio, the terms at i and N−i deviate with opposite signs at first order. Some matching across terms is needed, so I would keep the author's proof.

**Opposite condition.** The reverse inequality is false. For N = 5 and payoffs (a,b,c,d) = (0,2,7,0) the fitnesses are f = (8,6,4,2), g = (7,14,21,28). Both types can invade, yet T = 303750/15811 ≈ 19.21 < 20. AS already show this effect in Fig. 3.

## Lean

I rebuilt everything in a scratch copy with `bash verify`. All stages passed, including the mutation tests. There is no `sorry`, `native_decide` or added axiom. Both theorems depend only on propext, Classical.choice and Quot.sound.

* `Fast.moran` proves: for n ≥ 2, positive f and g on 1..n−1, and g/f nonincreasing there, AS Eq. 24 is at most n(n−1).
* `Fast.third` proves the same for affine f and g with the two strict endpoint comparisons.
* `tfix`, `up`, `Q`, `D` and `R` match AS Eqs. 24, 4 and 7, with correct index shifts.
* Lean does not prove that Eq. 24 is the conditional expectation, does not prove strictness, and contains nothing about Claim B. faithfulness.md and RESULT.md both say so. The faithfulness note is honest.

## Claim B: size of minimum fixation probability

* **Constants, computed independently** (30-digit quadrature, inner integral in closed form with erfi): s* = 2.341623982718819251049, C* = 1.12526346770320158937. Both lie in the claimed intervals.
* **Finite sizes.** w = 0.05, 0.01, 0.002, 0.0005 give N_min = 53, 241, 1177, 4690. The difference N_min − s*/w is 6.17, 6.84, 6.19, 6.75, consistent with O(1). T/N² is 1.1044, 1.1210, 1.1243, 1.1250.
* **Uniqueness of s*.** The density of F, the integration by parts with the jump at E, and J′(s) ≤ J′(0) < 0 are all correct.
* **Compact range.** Expansion (9) to second order with an O(w³) remainder is what (10) needs, and it is available. Second differences are wH″ + O(w²). This gives O(1) and at most two adjacent tied minimizers.
* **Tails.** I rederived the derivative of log q in the size, its sign for j ≥ j0, the block 1/w ≤ j ≤ 2/w giving a decrease of at least c/(nw)², the small-index cost Cw/n², and the added term. All are uniform in n.
* **Edge α = β.** The swapped matrix (d,c,b,a) is correct, and exactly one cutoff moves at each step. The multiplier's possible increase is at most Cw/n² because L ≤ 0. Multiplied by a sum of size O(1/w) it is O(1/n²), a factor w² below the main decrease. Correct.
* **Classification.** For α = β the second-order term of L is −w²α(a−d)/6. For a = d also, b = c and L = 0 exactly by reflection. Numerically, up to N = 40/w and at w = 0.02 and 0.01, games with α > β, or α = β and a ≥ d, had one turn. (1,5,2,4), with α = β and a < d, had a second turn, as the theorem predicts. (3,4,5,3), with α < β, had none.
* **Time limit (7).** The Riemann-sum argument, including the endpoints, is correct.

## Required fix

1. RESULT.md, first section. The quoted sentence is on p. 18 of the arXiv PDF. Page 19 holds the figure. Replace
   `[Pires and Broom, Appendix A, Fig. 6a](https://arxiv.org/pdf/2207.07716#page=19)`
   with
   `[Pires and Broom, Appendix A, p. 18 and Fig. 6a](https://arxiv.org/pdf/2207.07716#page=18)`

## Strongly recommended before publication

2. RESULT.md, end of the third-conjecture section. A reader of AS §5 will ask about the other two conjectures. Once EXTENSION.md has been reviewed, add:
   `The same theorem gives the first conjecture of that section (a > c and b < d), again strictly for N ≥ 3, because (N−2)(ad−bc) + b(d−b) + c(a−c) + (b−c)² > 0 makes g_i/f_i decrease. The second conjecture is false: at N = 10000 the payoffs (0,1,0.00016,0.99942) satisfy its premise and give T < 0.95 N(N−1).`

## Not checked

* The coefficient certificate for N ≤ 100, beyond rerunning the author's checker and confirming that the count formula sums to 4,406,324. Nothing in either theorem depends on it.
* The prior-work searches, beyond a Semantic Scholar citation listing (307 records, screened by title) and one arXiv query. Web search was unavailable to me.
* Altrock–Traulsen's weak-selection derivative was confirmed numerically in one case, not rederived.
* Any explicit threshold for "sufficiently small w". The author claims none.
