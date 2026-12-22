# Open questions

Nothing on this page is proved. $`H_{\max}`$ is the height $`H`$ of the largest embedded cusp of a hyperbolic knot, as defined in the [README](README.md). $`C`$ is the crosscap number and $`g`$ the genus.

## Three pairs with equal heights

**Conjecture.** $`H_{\max}(12n_i)=H_{\max}(12n_j)`$ for each of these three pairs.

| $`i`$ | $`j`$ | integer part of $`10^{30}H_{\max}`$, proved for both knots |
|---:|---:|---:|
| 206 | 227 | 12302135230278308265960040407030 |
| 364 | 365 | 12179344041971496420012273369849 |
| 671 | 682 | 12138608544169864787738287820358 |

`python3 pairs.py` proves these 30 decimals. Agreement to 30 decimals is not a proof of equality.

These repeated heights occur among the 22 knots of the theorem. They are not isolated. Among the 7,847 hyperbolic knots compared here there are 360 groups of knots with equal height to nine decimals, and each group also has equal volume to eight decimals. The Conway notations and polynomials suggest that the three pairs are mutants, which we have not proved. Mutation preserves volume, so it is the natural explanation to test. Equal volume alone is not enough: 11 equal-volume groups, such as 5_2 and 12n_242, have different heights.

To settle the conjecture, one could show that the pairs are mutants and that this kind of mutation preserves the cusp shape and the maximal cusp. We have done neither.

## Is the inequality strict?

The proof gives $`H_{\max}\le 6(\min(C,2g)-1)`$ for every hyperbolic knot in the three-sphere.

**Question.** Is $`H_{\max}<6(\min(C,2g)-1)`$ always?

It is strict for all 2,397 hyperbolic knots with a known value in KnotInfo and for all 4,877 hyperbolic alternating knots with 13 crossings. The closest case is 9_35, of genus one, with a height between 5.888412 and 5.888415 against the bound 6. The evidence is weak, since these tests do not exclude equality or a sequence of knots that approaches it. The proof shrinks the cusp slightly, so it gives only the weak inequality in the limit.
