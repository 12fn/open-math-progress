# Prior work and credit

Checked 22 December 2026. **We found no earlier proof, claimed solution or running project that covers any of the four full statements.** Two of them are partly known. Not finding one is not proof that none exists, and we do not claim to be first.

| Statement | What was known | What we did not find |
|---|---|---|
| **The order of visits** (Theorems 1 and 2) | Partly known. The assumed rules give a fixed cycle. | That these rules are best among all policies for more than two channels, and the discounted version |
| **Three channels need more than a timer** (Theorem 3) | Partly known. Numerically, cool-off beats call-gapping. | A proof, the failure of cool-off, and that the timing depends on the second belief |
| **The loss with many channels** (Theorem 4) | The benchmark $`G`$, and geometric bounds in slotted models | A rate for the best reward in this model, or its leading constant |
| **Unequal speeds** (Theorem 5 and the example) | Greedy failure with equal stationary probabilities in another model | A wrong choice among hidden channels with continuous observation and a fee per change |

## The source

Jiesen Wang, Yoni Nazarathy and Thomas Taimre, *The value of information and efficient switching in channel selection*, [*Probability in the Engineering and Informational Sciences* 37(4) (2023), 907–927](https://doi.org/10.1017/S0269964822000286), first online 25 August 2022, and [arXiv:2101.03888v2](https://arxiv.org/abs/2101.03888v2). We read arXiv v2. **The journal text is behind a paywall and was not compared line by line.** We saw its abstract and references.

These things are theirs:

* **The model** with a fee per change and only the selected channel seen.
* **The fixed cycle under the assumed rules.** In §2 they leave only bad channels and go to the one with the highest belief. They note that this is the channel unused for longest, which "naturally yields round-robin behavior".
* **The two timer families,** call-gapping and cool-off, and that cool-off is a threshold on the belief of the next channel. Theorem 2.2 and §4 find the best timers for two channels and for their approximate model with $`n=\infty`$.
* **The benchmark** $`1-c(1-\gamma)/\gamma^2`$ for $`c<\gamma^2`$, from that approximate model, where every new channel is a fresh draw.
* **The numerical comparison.** §5 and Table 1 report that the best cool-off beats the best call gap for three or more channels, for example by $`0.00385\pm0.00029`$ at $`\gamma=0.2`$, $`n=3`$. They conclude that the difference is small and that the simpler call gap is probably preferable in practice.

They write in §6 that they did not study optimality among all possible policies. Their conjecture there, for two channels, is the subject of [our earlier page](../channel-switching-optimal-policies/README.md).

## Related work

* **Sahand Haji Ali Ahmad, Mingyan Liu, Tara Javidi, Qing Zhao and Bhaskar Krishnamachari,** [*Optimality of myopic sensing in multichannel opportunistic access*](https://doi.org/10.1109/TIT.2009.2025561), *IEEE Transactions on Information Theory* 55(9) (2009), 4040–4050, [arXiv:0811.0637](https://arxiv.org/abs/0811.0637). They prove for any number of identical, positively correlated channels that going to the largest belief is optimal, also under discounting and for the average. Time is divided into slots and changes are free. This is the closest relative of Theorems 1 and 2. With a fee one must also decide when to leave.
* **Qing Zhao, Bhaskar Krishnamachari and Keqin Liu,** [*On myopic sensing for multi-channel opportunistic access: structure, optimality, and performance*](https://doi.org/10.1109/T-WC.2008.071349), *IEEE Transactions on Wireless Communications* 7(12) (2008), 5431–5440, [arXiv:0712.0035](https://arxiv.org/abs/0712.0035). They describe the circular order in the slotted model. Their Corollary 2 is a precedent for geometric rates: a lower bound on the throughput approaches its limit geometrically as channels are added.
* **Chih-ping Li and Michael J. Neely,** [*Exploiting channel memory for multiuser wireless scheduling without channel measurement: capacity regions and algorithms*](https://doi.org/10.1016/j.peva.2011.01.007), *Performance Evaluation* 68(8) (2011), 631–657, [arXiv:1003.2675](https://arxiv.org/abs/1003.2675). Equation (7) of the arXiv version bounds a gap for round-robin rules geometrically, again with slots and no fee.
* **Azam Asanjarani and Yoni Nazarathy,** [*The role of information in system stability with partially observable servers*](https://doi.org/10.1007/s11009-019-09750-4), *Methodology and Computing in Applied Probability* 22(3) (2020), 949–968, [arXiv:1610.02781](https://arxiv.org/abs/1610.02781). They show numerically that the greedy choice between two servers can fail although both have the same stationary probability 0.5 and differ only in how fast they change (Figure 4 of the arXiv version). There are slots and no fee. With two servers there is no choice among several hidden ones after deciding to leave.
* **Zixuan He,** [*Performance loss and long horizons for imperfectly observed bandits*](https://worldresearchstate.com/research/papers/WRS-P010226/v/1/), World Research State, WRS-P010226, 18 December 2026. Theorem 2 has three positively correlated arms with equal stationary probabilities for which the Whittle index rule is not optimal. The setting has noisy feedback, unequal rewards, slots, discounting and no fee.

The method, a bounded function added to the reward and checked against every action, is standard for such control problems.

## Limits of the search

* The search covered arXiv, Crossref, OpenAlex, OpenCitations, Semantic Scholar, Zenodo, DataCite, MathOverflow, OEIS, GitHub, the authors' publication pages and several public collections of AI-produced mathematics, by title, identifier and key terms.
* The citation indexes list no paper citing the source. OpenAlex refused its list of citing papers (HTTP 429). Some other requests were refused or asked for a human check. We did not go round any refusal.
* Work that is not indexed, very recent, or under other names would be missed.
* No separate search was made for the referee's [proposition](audit-opus/EXTENSION.md) on largest-belief rules that may leave good channels.
