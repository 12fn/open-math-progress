# Open questions and numerical hints

The rule: start with one machine per station and add one machine at a time where the throughput rises most. The *loss* is the relative distance to the best throughput.

## Open

* Any constant above $`1/2`$: does the rule always reach a larger share of the best throughput than one half? Proved: at least $`1/2`$ ([Theorem H](proof.md#10-theorem-h-at-least-half-in-the-closed-network)). By [Theorem J](proof.md#12-theorem-j-two-heavy-classes-are-worse-than-one) no constant above $`3000/3169=0.9467`$ is possible. The method of Theorem H cannot give more than $`1/2`$.
* The exact supremum of the loss. It is at least $`169/3169=0.0533`$ and at most $`1/2`$.
* The best constant for the rule in the averaged model. There it lies between 0.7 ([Theorem L](proof.md#14-theorem-l-greedy-reaches-at-least-07-in-the-averaged-model)) and $`3000/3169`$.
* For which numbers of stations $`M`$ and jobs $`N`$ is an allocation that no single move improves always best? Yes for $`M\le2`$ and for $`N\le4`$. No for $`M\ge4`$ and $`N`$ from 5 to 200, and for $`M\ge4`$ and all large $`N`$ ([Theorem Q](proof.md#16-theorem-q-from-five-jobs-on-single-moves-can-stop-too-early)). Open: $`M=3`$ with $`N\ge5`$, and $`M\ge4`$ with $`N`$ between 200 and a threshold that was not computed.
* An explicit $`N_0`$ in Theorem B: a number of jobs, given the workloads and the number of machines, from which on the rule is optimal.

## Guesses, with their evidence

These are guesses, not results. A third AI referee looked for counterexamples to the first four in floating point and found none. That is not proof.

1. **Averaged worst case.** The least ratio of rule to best in the averaged model is $`0.946566\ldots`$, reached with one light type and two heavy types of stations. *Evidence:* two programs, not published here, give the value for this shape. Three heavy classes, and random searches with up to six types, gave nothing worse. The referee's own search over one to four heavy types got no lower than 0.947258. *Weakness:* the search space was chosen by hand, and one heavy class was thought to be worst before. The referee's search did not find the shape with 0.946566 by itself.
2. **Three stations.** For $`M=3`$ and every $`N`$ an allocation that no single move improves is best. *Evidence:* no counterexample in 2853 searches that were tuned to ties, with $`N`$ from 5 to 39. The same program finds counterexamples for $`M=4`$ easily. The referee tried 20448 more pairs with $`N`$ up to 60 and wider patterns of exchange, also without a counterexample. *Weakness:* floating point; only certain patterns of exchange.
3. **Four stations.** For every $`N\ge5`$ there is an allocation that no single move improves and that is not best. Proved for $`N`$ from 5 to 200 and for all large $`N`$. The numbers in between are open. (The part from 41 to 200 was found by the referee and read by one other AI session only.)
4. **Such allocations are nearly best.** Their loss is at most 0.5 % in every closed network and tends to 0 as $`N`$ grows. *Evidence:* the largest loss found is 0.18 % ([section 16](proof.md#16-theorem-q-from-five-jobs-on-single-moves-can-stop-too-early)). *Weakness:* the search was tuned to one pattern with four stations. Proved is only that the loss is at most $`1/2`$.
5. **The averaged constant 0.7 in closed networks too.** The rule reaches at least 0.7 of the best throughput also in closed networks and not only in the averaged model, at least when every type of station is repeated many times. *Evidence:* the theorem for the averaged model, and no worse case than about 0.947 seen. *Weakness:* there is no proof of the passage to the limit when the rule runs on the throughput of the closed network. The referee did not test this one on its own.

## Hints from computation, not proofs

1. **Largest loss.** *A question, not a conjecture:* is the supremum of the loss near 5.34 %? Networks with one light station and many equal heavy ones give $`1-3/R^*=0.05274`$ in the limit, with $`R^*=3.16703\ldots`$ (numerical). An earlier version of this page reported that a short and weak random search found nothing larger with two and three heavy types. Two heavy types do give more: $`169/3169=0.05333`$ is proved in the limit, and about 0.05343 is the largest value seen numerically, in the averaged model (guess 1 above). The second referee searched again: about 980,000 networks with 3 to 6 stations and up to 24 jobs (smallest ratio of rule to best 0.98734), and 7.6 million cases of the averaged model with up to four groups of equal stations (smallest ratio 0.96084). Neither search came near the bound of Theorem J. These programs are not published here. Searches of this kind are not evidence of an upper bound.
2. **The changed rule.** The allocation with the largest rate in the averaged model loses less than $`1/\sqrt N`$ ([section 11](proof.md#11-theorem-i-closed-against-open-and-a-changed-rule)). The largest loss we have seen is 7.05 %, at $`N=5`$, $`C=7`$ and workloads $`(36,5)`$ (`checks/check_three_rules.py`). We do not know how good the bound is.
3. **Small networks.** The largest loss we have seen with three stations is 0.71 %, at $`N=10`$, $`C=7`$ and workloads $`(4825,9999,10000)`$. The rule ends at $`(2,2,3)`$, and $`(1,3,3)`$ is better. The numbers of this case are exact (`checks/check_three_station_loss.py`), but larger losses may exist.

## Settled during the work

* **Equal workloads.** It was a conjecture of ours that the rule is optimal when all workloads are equal. It is now proved ([section 8](proof.md#8-theorem-f-equal-workloads)) and may be known. An equivalent form of the main step: with two stations of equal workload, moving one machine towards balance does not lower the throughput.
* **Half in the closed network.** It was a guess of ours that the rule always reaches at least half of the best throughput in the closed network, not only in the averaged model. It is now proved ([section 10](proof.md#10-theorem-h-at-least-half-in-the-closed-network)).

## Withdrawn

* **"Closed networks have no bad allocations that single moves cannot improve."** This guess is false ([section 16](proof.md#16-theorem-q-from-five-jobs-on-single-moves-can-stop-too-early)). 500,000 random networks in floating point and 400 in exact arithmetic did not show it. The failures need near-ties of relative size about $`1/N^2`$, and random workloads almost never have them. Searches for such examples should be tuned to ties.
