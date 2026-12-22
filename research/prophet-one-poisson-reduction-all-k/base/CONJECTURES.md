# Structural patterns and evidence

## Proved

* Increasing order is worst for every capacity. At a price-cell vertex for interior probabilities, lower positive prices are ties at strictly increasing indices in backward time. See [§2](proof.md).
* A single limiting rare offer suffices. The first-success comparison pays for every deficit simultaneously. See §3 and the [Lean checks](lean/README.md).
* A finite count with $`s<k`$ sure successes can preserve its capped law with at most $k-s$ distinct interior probabilities, since the first nonzero coefficient fixes $s$. The compact closure and uniform shortening are in §§5–7.
* The matched Poisson means of successive cumulative probabilities are weakly decreasing for every finite Bernoulli sum (§8). For the last block, keeping its zero probability fixed and extending all its means by the first is sufficient for the online value and can only improve the prophet value. This gives a single Poisson there if its zero mass is positive. At zero mass the extension is the saturated count $k$.
* The four-slot enclosure in §8 is proved. The finite ratios below are upper witnesses only.

## Open hypotheses

**One Poisson per block might suffice for the minimum at every capacity.** Evidence includes the supplied three-choice argument, the last-block observation above and the quality of the four-slot witness relative to a certified lower bound. The table gives exact finite tests near a Poisson search point. For each row use size 512, probabilities equal to the integers shown divided by $2^{19}$ and $J=10^6$ in §4. The final column is a strict upper bound with the direct finite ratio also strictly above that number minus $10^{-10}$. See [verify.py](verify.py).

| $k$ | Numerators in order $1,\ldots,k-1$ | Finite upper |
|---|---|---|
| 2 | 1260 | 0.6269305582 |
| 3 | 1178, 1379 | 0.6852984259 |
| 4 | 1194, 1125, 1511 | 0.7216587774 |
| 5 | 1208, 1097, 1157, 1625 | 0.7473589789 |
| 6 | 1209, 1120, 1072, 1202, 1724 | 0.7668233905 |

**The ordered-mean relaxation of §8 might have a minimizer constant within each block.** This would imply exactness of the relaxation and the preceding hypothesis, allowing saturation at an infinite mean. Exploratory floating coordinate moves on contiguous parameter groups for $k=3,4,5$ found near-constant groups, with best ratios around 0.68524, 0.72163 and 0.74736, respectively. These were small local searches. Neither global optimality nor the pattern is certified. Replacing an early block by a Poisson with equal zero probability generally changes subsequent online prices, so the last-block argument alone cannot establish it.

In the finite examples the last mean is largest for $3\le k\le6$. This is an observation about these witnesses only. No claim about arbitrary optimizers or asymptotics follows. The unrestricted-law reduction is not assumed.
