SOUND

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee: AI agent (Anthropic Claude), 22 December 2026. No human expert review. I found no error in Theorem 1, Lemmas 2-3, Theorems 4-8 or section 12. Three wording edits are recommended below. None affects a proof.

## Source and reading
- Chen, Shepp, Yao, Zhang (2005), full text read in part: sections 1, 2 (first half of the proof), 4, 5. Model p. 122, recursion (1) and one-step inequality p. 123, conjecture p. 137 all match. The Dubins-Savage statement on p. 122 covers "subfair or fair", every r > 0, no deadline, stakes up to the whole fortune. That is exactly what section 5 uses (payout r < 1, w <= 1/(1+r), equality included).
- Chen, Shepp, Zame (2004): only the abstract page was obtainable; the PDF link returned an HTML page. Its Conjecture 1 was **not** compared directly. The 2005 paper restates it.
- Reading used: target grows, then success is checked (the paper's model). If success is checked before growth, the same criterion holds, including the additional fortunes. See [before-growth.md](../before-growth.md).

## Proof, step by step (all by hand)
- **Reduction (section 2).** Correct for randomized history-dependent (measurable) strategies: the absorbed bold value is a supermartingale. Checked y = 0, x = b, zero stake, all-in, child >= 1 (bold's losing child is at least y), S = t, and parent exactly b.
- **Lemma 2.** Both branches of the recursion for T, M <= max(b/Q, 1/p), T(1) = 0, and p*max(b/Q,1/p) = max(1,b/r). Correct at 0 and as x tends to 1.
- **Lemma 3.** The hypothesis rz < b is used exactly to make r + r^2 u < 1 so that (2) applies. In Case I it is automatic (rz < r <= b, including b = r). In Case II the complementary range rz >= b is treated separately.
- **Section 5.** B = H o P holds on both branches, including v = 1. (9) and the transfer of D = 0 are correct, including P(x)+P(y) <= 1. Dubins-Savage is applied only to the zero-inflation game at win probability w <= p.
- **Section 6.** A, C, D, E are suprema of bounded functions together with zero, hence finite. C <= (q^2/w)A and then A <= max(w,q/w)A hold if any is zero. (T) with equality is enough. b = r falls in Case I, whose shift needs only 1/b >= b.
- **Theorems 4, 5.** Slope of K at least 4 against Lipschitz constant below 3; K(p) = d. Upper semicontinuity, openness and convergence to H near zero inflation are correct. The example fractions 5/16, 8/21, 798/1849 are correct.
- **Theorem 6.** Both constants rederived: (2w-1)A <= Delta, E <= wqA, factor f/b^2, geometric sum (1+alpha)/alpha.
- **Theorem 7.** Rounding down to affordable costs, the surplus argument, upper semicontinuity at the limsup, Borel measurability, and vanishing live mass are all correct. The limsup stake attains V.
- **Section 10.** 15/16, 11/32 < b^4 and the strict bound below 1/3 are correct.
- **Theorem 8.** Left continuity including at a_*, one equality per finite prefix, strict jumps, expansion argument for density, and the covering bound (n+1)(1-Q^J)^floor(n/J) are correct. The nonemptiness test at w = w_* is correct.
- **Section 12.** Error bookkeeping and entry count are correct.

## Lean
Rebuilt in a scratch copy with Lean 4.33.1: compiles, axioms only propext, Classical.choice, Quot.sound; no sorry. `Global.criterion` takes: two `Model`s (same a, r, b; win probabilities w and p), `ZeroGame p w H`, nonnegativity of B and P on x >= 0, monotonicity of B and P on the whole line, and p(1+r) = 1. All are met at once by the true bold functions extended by 0 below 0 and by 1 above 1. None is stronger than [lean/faithfulness.md](../lean/faithfulness.md) says. `ZeroGame.ds` is Dubins-Savage as an assumption, as [lean/faithfulness.md](../lean/faithfulness.md) states. `Improvement` covers 0 < s < f < 1; endpoint stakes are covered by `Global.stakes`. Lean does **not** cover: that the bold probability satisfies these inputs, the passage to arbitrary strategies, or sections 7-12. The prose says so.

## Own numerical tests (programs/)
- One-step inequality over all pairs among 1,500 jump points of B, 1,436 triples: 1,196 satisfying (T), concentrated at the switch (relative distance down to 1e-7), at exact computed equality, at b slightly above r, and at low payout; 240 failing.
- Two of the 1,196 were flagged as violations (r = 0.0437 and 0.0346, w = p, excess 2e-6 and 2e-5). **These were errors in my program**: it cut orbits at 300 steps, and w^300 is about 1e-5 there. At 120 digits the flagged pairs have excess -3.1e-7 and -1.3e-5. Quad arithmetic with a longer cutoff, on the 18 triples with r < 0.12 from the two flagged seeds, gives a maximum excess of 4e-23, below the cutoff. The other 1,194 stayed below the 1e-11 flag level (at most 1e-15 in the two seeds without flags).
- Of the 240 failing triples, an improvement above 1e-11 was found in 218. The other 22 were not detected by this search at that tolerance.
- The proof's constructed bet, 304 failing triples, 80 digits, some within 1e-12 relative of the switch: excess equals w^(2m+1) q Delta every time.
- Value iteration with probabilities rounded down and up (6,000 levels), 24 triples: brackets for the best gain agree with (T) and with (11). The upper brackets are only 0.001 to 0.006 wide, so this is a consistency check, not proof of zero gain.
- 20,000 random points: B = H o P to 2e-15; no violation of (6), Lemma 3, or D <= 0 for b <= r. 60 zero-inflation games: no violation of (7).
- The switch at r = 3/4 fell strictly over 19,999 inflations, from about 4/7 to 0.53106.

## Required fixes
None.

## Recommended wording
1. proof.md section 1, replace "the classical zero-inflation subfair theorem of Dubins and Savage" by "the classical zero-inflation theorem of Dubins and Savage for subfair or fair primitive casinos".
2. proof.md section 1, after "at fair odds with the same inflation." add: "Here fair odds always means w = 1/(1+r), fair without inflation. Chen et al. (2005), p. 137, instead call an inflated casino fair when w = b."
3. proof.md section 1, replace "including randomized history-dependent strategies" by "including measurable randomized history-dependent strategies".

## Not checked
- github.com and raw.githubusercontent.com: not read (time restriction). Would have checked 12fn/open-math-progress and the sniper repository for earlier or overlapping claims.
- Novelty: the web search budget was exhausted, OpenAlex returned 429. Semantic Scholar's citing titles for both papers show no evident settlement; I read titles only.
- The Dubins-Savage book itself (relied on the 2005 paper's statement), the 2004 full text, and the already refereed [earlier page](../../bold-play-under-inflation/README.md) apart from Region.lean and the parts proof.md repeats.
- The author's optional grid (`--grid`) was not rerun; no theorem uses it.
