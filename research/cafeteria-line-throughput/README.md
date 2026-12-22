# Which orders slow a cafeteria line down most, and is its throughput concave?

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** The two main results ([proof.md](proof.md)) were written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee found no error in a proof step and asked for corrections to scope and quotation. These have been applied. A second AI referee (also Anthropic Claude) then read the corrected text without seeing the first report, rederived every step, and found no error. The further results in [changing-orders-and-loads.md](changing-orders-and-loads.md) were written by the first referee and checked by one more AI session and by the second referee. **Lean checks the core of both main results, not everything**, see below.

**Throughput is not concave. Among schedules that repeat one permutation, the ascending one minimizes throughput.** The first statement refutes a conjecture of Weber and Weiss (1994) for every line of three or more stations. The second proves another conjecture of theirs, read as a statement about one repeated order. If the order may change from cycle to cycle, it is false.

**Links:** [proofs](proof.md) · [changing orders, and what survives of concavity](changing-orders-and-loads.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

Picture a narrow cafeteria counter with $`M`$ stations in a row. Customers walk along it in single file. Nobody can overtake, and there is only room for one person at each station. Every customer wants exactly one dish, which takes one minute to serve. They pass all other stations without stopping, unless someone is in the way. There is always a next customer waiting. How many customers leave per minute in the long run? This number is the *throughput*.

It depends on who stands behind whom. If the first customer wants the last station, the next one the station before it, and so on, all are served at once. In a bad order, people wait behind each other.

**Random requests.** Suppose each customer picks a station at random, with fixed probabilities, the *loads*. Weber and Weiss conjectured that throughput is a concave function of the loads. That would mean that the average of two choices of loads is never worse than the average of the two results. It would also help to find the best loads, since a concave function has no false peaks. The conjecture is false. Here are three stations and loads in fifteenths:

| loads | throughput |
|---|---|
| 1, 1, 13 | 50625/44381 = 1.14069 |
| 2, 1, 12 | 1875/1537 = 1.21991 |
| 3, 1, 11 | 625/481 = 1.29938 |

The middle row is halfway between the others. Concavity would need at least 1.22003 there. The gap is small, but it is exact: the outer two values minus twice the middle one give 8180000/32810740157, which is positive.

**Planned requests.** Now choose the order yourself, and repeat it forever, with one customer for each station per cycle. Which order is worst? Weber and Weiss conjectured that it is 1, 2, 3, …, $`M`$: the first customer wants the first station, and so on. This is correct if every cycle uses the same order. The throughput is then 2 for even $`M`$ and $`2M/(M+1)`$ for odd $`M`$, and no other repeated order is slower.

**If the order may change, worse schedules exist.** With two stations, repeating 1, 2 gives throughput 2. Alternating 1, 2 and 2, 1 gives only $`4/3`$. The least possible value for every $`M`$ is on a [separate page](changing-orders-and-loads.md). It is $`3/2`$ for every even $`M\ge6`$.

## Exact statements

**The model.** Station $`j`$ can hold one customer. Customer $`i`$ needs one unit of time at station $`s_i`$ and none elsewhere, moves on as soon as the next station is free, and blocks the station until then. The supply of customers never ends.

**1. Loads.** The conjecture is on p. 903 of the paper:

> the throughput is a concave function of the loads, in which case any local optimum is global

The loads are the request probabilities $`p_1,\ldots,p_M`$, so the domain is the probability simplex. For three stations Weber and Weiss's own Proposition 2 (p. 900) gives

```math
\Lambda(p,q,r)=\frac1{1-pq-pr-qr-p^2r^2} .
```

**Theorem 1.** For every $`M\ge3`$, throughput is not concave in the loads, not even on the loads that are all positive. For $`M\le2`$ it is concave.

For $`M=3`$ [the proof](proof.md#the-sign-along-every-three-station-end-to-end-transfer) also says exactly where the curve bends upwards when load is moved between the two end stations.

**2. Schedules.** The conjecture is on p. 897:

> We conjecture that the worst schedule that can be based on cycles of length M is to order the customers in each cycle so that they need service at stations 1, 2, …, M − 1, M.

**Theorem 2.** Let one permutation of the $`M`$ stations be repeated forever. Then the throughput is at least

```math
\frac{M}{\lceil M/2\rceil},
```

and the ascending order attains it. Other orders can tie.

* **What "cycles of length M" means matters.** Theorem 2 needs the same permutation in every cycle. The paper treats longer cycles separately, which supports this reading. If each cycle may use its own permutation, the conjecture is false, by the example with two stations above.
* **Direction.** A remark in brackets after the conjecture in the paper describes the opposite order. The rates given there belong to the ascending order, in the order of arrival. The descending order is the best one, with throughput $`M`$.
* **More general counts.** If each cycle requests station $`j`$ exactly $`n_j`$ times, always in the same order, then sorting the requests in ascending order again gives the least throughput. Formula (6) in [proof.md](proof.md#extension-to-any-fixed-multiplicities) gives its value.

## Why it works

*Loads.* Once the formula for three stations is known, a counterexample is just arithmetic. For more stations add stations with load zero, then move slightly into the interior. The throughput depends continuously on the loads, so the strict inequality survives.

*Schedules.* The departure time of customer $`n`$ equals the length of the longest strictly increasing subsequence of $`i+s_i`$, for $`i=1,\ldots,n`$. In a long subsequence some position in the cycle must come back. Between two visits, $`\ell`$ customers with different stations are chosen over $`k`$ cycles. Whenever the station number falls, customers must be skipped, and this gives $`2\ell\le kM+1`$. Cutting out such pieces one after another bounds the whole subsequence.

## What Lean proves and what it does not

Lean 4 with Mathlib checks two files. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.

* **Loads, three stations:** the table of transitions, that the balance equations have exactly one solution, the formula for its mean, and the failure of the midpoint inequality.
* **Schedules:** starting from the recurrence for departure times, every repeated permutation has a limiting throughput along whole cycles, and it is at least that of the ascending order, which is $`M/\lceil M/2\rceil`$.

**Not in Lean:** that the recurrence describes the physical line, that the balance equations and the mean are those of the table (compared by eye), the probability limit, more than three stations, the step from whole cycles to all times, general counts, ties, the curvature statement, and everything in [changing-orders-and-loads.md](changing-orders-and-loads.md). See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The model, both conjectures, the three-station formula, and the rate of the ascending order** are due to Richard Weber and Gideon Weiss, [*Operations Research* 42 (1994), 895–912](https://doi.org/10.1287/opre.42.5.895).
* **The coordinates $`i+s_i`$** were used for buffet lines by [Zixuan He](https://doi.org/10.5281/zenodo.25215449) on 15 December 2026. James Martin (2002) described blocking networks by paths of maximum weight.
* **The three loads and the idea of the subsequence** came from an earlier AI literature search for this project.
* **What we add**, as far as a limited search shows: that the formula violates concavity, the extension to all longer lines, and the comparison with all other repeated orders.

We found no earlier answer, but we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* The paper's best loads for three and four stations have their own proofs and are not affected. For five to ten stations the paper reports loads found by numerical search. We do not say that they are wrong, only that concavity cannot be used to show that they are best.
* The other conjecture on p. 903, that the best loads are symmetric, stays open for five or more stations.
* The model is idealized: service takes exactly one unit, walking takes no time, and there is no waiting room between stations. We make no recommendation for real cafeterias or production lines.

## Running the checks

From this folder, run `bash verify.sh`. The first part needs only Python 3 and takes under a minute. The Lean step needs `lean` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | The three throughputs and the gap from the balance equations, and all repeated orders of 2 to 9 stations, in exact arithmetic. |
| `python3 checks/mutate.py` | The same, and that five damaged certificates are rejected. |
| `python3 checks/changing_orders.py` | The least throughput with changing orders, exactly for up to 7 stations, and the schedules that attain it for up to 30. |
| `python3 checks/quasiconcave.py` | The four-station example, the identity behind the three-station proof, and the example with symmetric loads. |
| `bash lean/run.sh` | Compiles the Lean files and prints the axioms. |
| `bash verify.sh` | All of the above, except that `check.py` runs as part of `mutate.py`. |

Not part of `verify.sh`: `checks/reproduce.py` repeats the search over orders with another method, and `checks/count_minimizers.c` counts the worst orders for up to 13 stations.

The programs in `audit-opus/programs/` are the referee's own, with their output. Run them from that folder. Sizes 2 to 13 were run again for the log of `count_minimisers.c`. `extension_checks.py` prints a negative second difference for symmetric loads. It belongs to other loads than those on our page, whose value is checked in `checks/quasiconcave.py`.
