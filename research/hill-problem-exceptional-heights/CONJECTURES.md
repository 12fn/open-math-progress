# Patterns and evidence

All patterns needed for [the target](TARGET.md) are resolved by the
[proof](proof.md). The statements use the [theorem table](README.md).

| Pattern | Status and evidence |
|---|---|
| The exceptional set is finite on the full positive axis. | **Proved.** Exactly 23 heights, with 31 individual simple test zeros. The interval proof covers zero from the right and overlaps the analytic tail. |
| The off-diagonal tests never vanish. | **Proved.** The two plus entries are always negative. The complementary entries are their negatives by the symplectic pairing. |
| The six slope evaluations come in pairs. | **Proved.** The two arguments for a common slope sum to the trace. The blocks select different indices at each slope event. The positive P slope occurs twice, the negative P slope once and the C slope once. |
| The crossing defect near 0.6605 concerns the smaller index. | **Proved at first order.** The P1 velocity coefficient vanishes there for the smaller index. The other P block selects the larger index for this same test slope. Its physical P3 velocity uses the opposite slope. |
| Only one rotation folds and there is exactly one inflection while both rotations exist. | **Proved.** Events 1 and 3. The determinant identity extends through the stationary speed. There are four stationary indices including the three outside simple elliptic arcs. |
| The symmetric curvature test has extra zeros. | **Proved.** It has 13 simple zeros, from four stationary events, three zeros of the even coefficient, four zeros of the odd coefficient and two bracket-factor zeros. Only one of the last two is on a two-rotation curve. There is no equal-absolute-speed event with two simple elliptic indices. |
| The nonreal regime persists to infinity. | **Disproved.** It ends at event 21, after a curvature-test zero in the nonreal regime at event 20. |
| Ellipticity never returns above event 19. | **Proved.** The repeated index at event 21 exceeds 87 and the two real indices remain above one. Only two more events occur thereafter. |
| The high-energy indices grow like constant multiples of the cube of height. | **Proved.** The leading coefficients are $(3\pi\pm\sqrt{9\pi^2-64})/2$. The proof computes the first logarithmic corrections and the independent [checks](crosscheck.log) compare the transfer coefficients. |
| The full-axis leading constant in the qualifying pair count depends only on the rotation maximum. | **Proved.** The collision limits cancel in the summed variation. The result is $1+2w(h_1)$ times Euler's totient, with the error bound in README.md. |

## Outside the theorem

* The extension of the base shooting conclusion through failures of its
  sufficient conditions remains **conjectural**. Nearby nondegenerate
  branches in [the base proof](base/proof.md) provide the motivation.
  The calculation at event 2 alone cannot settle the first nonzero
  higher-order velocity term.
* Exact simultaneous resonances of the companion are **unclassified**.
  The counting bound controls their effect in aggregate. No assertion
  that they are absent is made.
