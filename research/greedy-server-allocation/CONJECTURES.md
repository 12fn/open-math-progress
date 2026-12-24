# Open questions and numerical hints

The rule: start with one machine per station and add one machine at a time where the throughput rises most. The *loss* is the relative distance to the best throughput.

## Open

* Any constant above $`1/2`$: does the rule always reach a larger share of the best throughput than one half? Proved: at least $`1/2`$ ([Theorem H](proof.md#10-theorem-h-at-least-half-in-the-closed-network)). By Theorem D no constant above $`18/19`$ is possible. The method of Theorem H cannot give more than $`1/2`$.
* The exact supremum of the loss.
* An explicit $`N_0`$ in Theorem B: a number of jobs, given the workloads and the number of machines, from which on the rule is optimal.

## Hints from computation, not proofs

1. **Largest loss.** *A question, not a conjecture:* is the supremum of the loss near 5.3 %? Networks with one light station and many equal heavy ones give $`1-3/R^*=0.05274`$ in the limit, with $`R^*=3.16703\ldots`$ This value is numerical; $`1/19`$ is proved. A random search over mixtures of two and three heavy types in the averaged limit found nothing larger. The search was short and weak. The second referee searched again: about 980,000 networks with 3 to 6 stations and up to 24 jobs (smallest ratio of rule to best 0.98734), and 7.6 million cases of the averaged model with up to four groups of equal stations (smallest ratio 0.96084). Nothing below $`18/19=0.9474`$ was seen. These programs are not published here. Searches of this kind are not evidence of an upper bound.
2. **The changed rule.** The allocation with the largest rate in the averaged model loses less than $`1/\sqrt N`$ ([section 11](proof.md#11-theorem-i-closed-against-open-and-a-changed-rule)). The largest loss we have seen is 7.05 %, at $`N=5`$, $`C=7`$ and workloads $`(36,5)`$ (`checks/check_three_rules.py`). We do not know how good the bound is.
3. **Small networks.** The largest loss we have seen with three stations is 0.71 %, at $`N=10`$, $`C=7`$ and workloads $`(4825,9999,10000)`$. The rule ends at $`(2,2,3)`$, and $`(1,3,3)`$ is better. The numbers of this case are exact (`checks/check_three_station_loss.py`), but larger losses may exist.

## Settled during the work

* **Equal workloads.** It was a conjecture of ours that the rule is optimal when all workloads are equal. It is now proved ([section 8](proof.md#8-theorem-f-equal-workloads)) and may be known. An equivalent form of the main step: with two stations of equal workload, moving one machine towards balance does not lower the throughput.
* **Half in the closed network.** It was a guess of ours that the rule always reaches at least half of the best throughput in the closed network, not only in the averaged model. It is now proved ([section 10](proof.md#10-theorem-h-at-least-half-in-the-closed-network)).
