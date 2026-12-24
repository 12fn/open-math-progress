# Open questions and numerical hints

The rule: start with one machine per station and add one machine at a time where the throughput rises most. The *loss* is the relative distance to the best throughput.

## Open

* An upper bound on the loss that does not grow with $`N`$. Only the trivial factor $`N`$ is proved.
* The exact supremum of the loss.
* An explicit $`N_0`$ in Theorem B: a number of jobs, given the workloads and the number of machines, from which on the rule is optimal.

## Hints from computation, not proofs

1. **Largest loss.** *A question, not a conjecture:* is the supremum of the loss near 5.3 %? Networks with one light station and many equal heavy ones give $`1-3/R^*=0.05274`$ in the limit, with $`R^*=3.16703\ldots`$ This value is numerical; $`1/19`$ is proved. A random search over mixtures of two and three heavy types in the averaged limit found nothing larger. The search was short and weak. It is not evidence of an upper bound.
2. **Half in the closed network.** *A guess:* the rule always reaches at least half of the best throughput. This is proved only in the averaged model. We saw no violation, but no search came near one.
3. **Small networks.** The largest loss we have seen with three stations is 0.71 %, at $`N=10`$, $`C=7`$ and workloads $`(4825,9999,10000)`$. The rule ends at $`(2,2,3)`$, and $`(1,3,3)`$ is better. The numbers of this case are exact (`checks/check_three_station_loss.py`), but larger losses may exist.

## Settled during the work

* **Equal workloads.** It was a conjecture of ours that the rule is optimal when all workloads are equal. It is now proved ([section 8](proof.md#8-theorem-f-equal-workloads)) and may be known. An equivalent form of the main step: with two stations of equal workload, moving one machine towards balance does not lower the throughput.
