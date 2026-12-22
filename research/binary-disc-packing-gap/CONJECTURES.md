# Beyond the theorem

## Unproved conjecture on the component containing 0.48

Let $`a_1,a_2`$ be the exact crossings in [Fernique, Corollary 1](https://arxiv.org/pdf/2107.14079#page=2), approximately 0.4378 and 0.5165. The definitions are the assignments to `a1` and `a2` on the two flow branches in the [ancillary Sage worksheet](https://arxiv.org/src/2107.14079v2/anc/lower_bound.sage). I conjecture that the connected component of
$`\{r\in(0,1):\delta(r)=\pi/\sqrt{12}\}`$ containing 0.48 is exactly $`[a_1,a_2]`$. This extrapolates the known lower-bound picture. I claim no priority for it.

**Evidence.** This proof covers every point of [0.4532, 0.4917]. Replay with the commands in README.md. With the two previously published intervals in Corollary 2 this gives [0.4445, 0.5145]. Corollary 1 gives strict advantage immediately outside the proposed component. The main reason to consider the conjecture is that the interior peaks in the earlier upper bounds disappear once large corners carry no potential and shared edge lengths enter the estimates at small discs. There is no certified coverage here of the short remaining strips next to the crossings. The two outer probes below test the proof method only.

**What failed.** I checked whether the charge table from the new interval could simply be continued to the outer edges of the published intervals. With the notation of proof.md, the ordinary corona test of Section 3 already needs the following slopes, even dropping the strict surplus.

| Ratio | Counts | Required ratio of deficit to angle mismatch | Certified open enclosure |
|---|---|---|---|
| 0.4445 | (4,0,0) | $`4e/(2\pi-4A)`$ | (0.28635, 0.28636) |
| 0.5145 | (1,4,0) | $`(e+2f)/(A+4G-2\pi)`$ | (0.37628, 0.37629) |

Run `python3 explore.py` for floating discovery, then `./check --outer < outer.txt` for an independent interval check. The diagnostic input gives the radius in ten-thousandths and bounds in hundred-thousandths. The mutation suite corrupts one of those brackets. The available slope at a wedge with two large neighbours is 0.22 on increases and at most 0.185 on decreases. Both tests therefore fail for those wedges. The bonus on a small-small side used for (2,2,1) has no such side at a two-large-neighbour wedge. These are failures of a sufficient condition, with no implication of a denser packing. I have not optimized new allocations in the remaining strips.

I saw no further supported pattern beyond the proved interval, its strict periodic consequence and this possible continuation.
