# Adding machines one at a time: when is the greedy rule best?

> **Checking status (24 December 2026): AI-generated, read by one AI referee, no human review.** The proofs in [proof.md](proof.md) were written by an AI agent (Claude). One fresh AI referee (Claude) read them, found no wrong step and asked for corrections of wording and scope, which are in. The referee also wrote sections 7 to 9 of the proofs; one other AI session checked those. Sections 10 and 11 (items 4 and 8 below) were added later, again written by an AI agent and read by one fresh AI referee, who found no wrong step. Two short passages there have been read by no referee and are marked. Sections 12 to 16 (items 9 to 13) were added last, written by an AI agent and read by one fresh AI referee, who found no wrong step. Three additions there come from that referee and were read by one other AI session only; they are marked. Separate AI audits looked for prior work. No human has read any of this, it has not been re-checked on our other machine yet, and nothing here is proved in Lean. Details are [below](#who-did-what).

**You want to place machines in a network with a fixed number of circulating jobs. The natural rule adds one machine at a time, each where it helps the throughput most. With two stations, or with one or two jobs, this is always best. From three stations and three jobs on it is not always best: there is an example for every such pair of sizes. But the rule never loses more than half of the best throughput, whatever the network.**

**Added later: the loss can come as close as you like to 169/3169 = 5.33 %, or be larger. And if you may also move machines afterwards, one at a time: with at most four jobs this always ends at a best allocation, while with five jobs or more it can stop just short of it.**

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit/AUDIT.md) · [second referee report](audit/AUDIT-half.md) · [third referee report](audit/AUDIT-better-constant.md) · [programs](checks/)

## In plain words

Think of a workshop with several stations. A fixed number of jobs, $`N`$, goes round and round between them. When one job is finished, a new one takes its place. This is a *closed queueing network*. Each station has some identical machines, and jobs wait when all of them are busy. The *workload* of a station is the average machine time that one job needs there per round. The *throughput* is the number of rounds finished per unit of time.

You have $`C`$ machines in all. How should you divide them among the $`M`$ stations?

There is a natural rule. Give every station one machine. Then add the others one at a time, always where the throughput rises most. This is called a *greedy* rule.

J. G. Shanthikumar and D. D. Yao studied this question in [*Operations Research* 36 (1988), 333–342](https://doi.org/10.1287/opre.36.2.333). They proved that the rule is optimal for two stations. They left the general case as a conjecture. We take the rule as it is restated by Deng, Gupta and Shroff ([arXiv 2007.06687](https://arxiv.org/abs/2007.06687)), since we could read only the abstract of the 1988 paper.

## The smallest example

Three stations, three jobs, six machines. The workloads are 55, 56 and 152.

![The path of the rule and the better allocation](picture.svg)

| Machines | Allocation | Throughput | |
|---|---|---|---|
| 3 | (1,1,1) | 49217/8164855 | start |
| 4 | (1,1,2) | 37665/4248727 | the rule |
| 5 | (1,1,3) | 112995/11868229 | the rule |
| 6 | **(1,2,3)** | **108291/10499365** = 0.01031405 | the rule |
| 6 | **(2,2,2)** | **138338/13412231** = 0.01031432 | the best of all ten |

Every step of the rule is strictly the best single step, so there are no ties to argue about. With four or five machines the rule is still right. At five machines it has put three at the slowest station. For six machines the best is two everywhere, and the rule never takes a machine back.

The loss in this example is tiny: 0.0026 % of the best throughput. With workloads 1100, 1101 and 3000 the same thing happens and the loss is 0.26 %. "Smallest" refers to the numbers of stations and jobs. We do not claim that the workloads or the number of machines are the smallest possible.

## Results

$`M`$ is the number of stations, $`N`$ the number of jobs, $`C`$ the number of machines. All service times are exponential, and the network has the usual product form ([exact definition](proof.md#0-model-rule-credits)).

**1. When the rule can fail.** The rule is optimal for all workloads and all $`C`$ exactly when $`M\le2`$ or $`N\le2`$. (Two stations is the 1988 theorem, and few jobs is easy.) For every $`M\ge3`$ and every $`N\ge3`$ there is an example in which each step of the rule is strictly best and the result is not optimal.

| Jobs | Workloads, machines | Rule | Better |
|---|---|---|---|
| 3 | (55, 56, 152), 6 | (1,2,3) | (2,2,2) |
| 4 | (12, 34, 65), 8 | (2,2,4) | (2,3,3) |
| 5 | (11, 30, 86), 9 | (2,2,5) | (2,3,4) |
| 6 to 59 | [one row for each](checks/table_N3_59.txt) | | |
| $`N\ge60`$ | $`(4,\,9,\,8(N-5))`$, $`N+3`$ | $`(1,3,N-1)`$ | $`(2,2,N-1)`$ |

The cases $`N\le59`$ are exact calculations. The last row is one family with a proof that rests on a computer certificate. There a tie may occur on the way for some $`N`$. It does not change the result, and an arbitrarily small change of the third workload removes it.

**2. Many jobs help, but not uniformly.** Fix the workloads and the number of machines. Then the rule is exactly optimal as soon as there are enough jobs, however ties are broken. How many jobs are enough depends on the workloads. No number works for all of them, not even with three stations and seven machines: with workloads $`(1-1/N^2,\,2,\,2)`$ the rule fails for every large $`N`$.

**3. How much the rule can lose.** There are networks whose loss is as close to $`1/19=5.26\,\%`$ as you like. Item 9 improves this to $`169/3169=5.33\,\%`$. Such networks need very many stations. One exact case: 101 stations, one with workload 50 and a hundred with workload 157, 580 jobs, 401 machines. The rule gives 2 machines to the light station, 4 to 99 of the others and 3 to the last one. One machine for the light station and 4 for each of the others is better. The rule loses **4.0936 %**. With three stations, the largest loss we have seen is 0.71 % (10 jobs, 7 machines, workloads 4825, 9999, 10000).

**4. The rule always reaches at least half.** In the closed network itself, the throughput of the rule is at least one half of the best throughput. This holds for every number of stations, jobs and machines, for all workloads, and however ties are broken. The same is true for every allocation that cannot be improved by moving a single machine. The proof has a finite part that a computer does in exact fractions ([section 10](proof.md#10-theorem-h-at-least-half-in-the-closed-network)).

We do not claim that $`1/2`$ is the best constant. The worst case known on this page reaches about 0.959 of the best, and item 9 shows that no constant above $`3000/3169=0.9467`$ can be right.

This is a statement about the greedy rule and about improving step by step. It is not the first guarantee for the problem. A simpler rule also reaches one half, by textbook bounds: keep the largest workload per machine as small as possible ([short argument](proof.md#1010-a-simpler-rule-with-the-same-guarantee)).

**5. Equal workloads.** If all workloads are equal, the rule always ends at an optimal allocation, for all $`M`$, $`N`$ and $`C`$ and however ties are broken. This may be known: we did not read Dallery and Stecke (1990) and the work of Yao and Shanthikumar in full.

**6. A price for each machine.** Suppose each machine costs something, and profit is throughput minus cost. It is tempting to stop as soon as no single machine raises the profit. This can miss the best profit by a factor that grows without bound with the number of jobs, already with two stations. For workloads 1 and 1 and price $`1/(N+1)`$ the factor is at least $`N(N-3)/(2(N-2))`$, for $`N\ge4`$. If only the machines beyond the first at each station are charged, the factor is at most $`N`$, and about $`N/2`$ does occur.

**7. An averaged model.** A common approximation replaces the closed network by independent open queues, tuned so that they hold $`N`$ jobs on average. There, too, the rule always reaches at least half of the best throughput; item 11 raises this to 0.7 for the averaged model. These proofs concern the averaged model only. For the closed network see item 4.

**8. Closed against averaged, and a changed rule.** Take any allocation. Let $`\lambda_N`$ be its throughput in the averaged model and $`\mathrm{TH}_N`$ its throughput in the closed network. Then $`\lambda_N\le\mathrm{TH}_N\le(N/y^*_N)\,\lambda_N`$. Here $`y^*_N`$ depends on the number of jobs only, and $`y^*_N\gt N-\sqrt N`$ ([section 11](proof.md#11-theorem-i-closed-against-open-and-a-changed-rule)). The lower half follows from a known theorem of Shanthikumar and Yao. We could not read Whitt (1984), so we make no claim that this comparison is new.

It gives a changed rule: take the allocation with the largest $`\lambda_N`$. It loses less than $`1/\sqrt N`$ of the best throughput in every network. This is a better guarantee for many jobs, not a better rule in typical cases. For $`N\le4`$ the bound $`1/\sqrt N`$ says no more than one half. In 700 small random networks the greedy rule always found the best allocation, while the changed rule missed it in 101 and lost up to 7.05 %.

*Items 9 to 13 were added later. A "single move" takes one machine from a station that has at least two and gives it to another station.*

**9. A larger loss.** The loss of the rule can come as close as you like to $`169/3169=5.33\,\%`$, or be larger. This is a limit with very many stations and very many jobs, and we do not write down a single network with such a loss. The networks have one light station and two kinds of heavy ones, instead of one kind as in item 3. Nothing shows that $`169/3169`$ is the largest possible loss ([section 12](proof.md#12-theorem-j-two-heavy-classes-are-worse-than-one)).

**10. Averaged model: single moves are enough.** In the averaged model of item 7, an allocation that no single move improves is best. This is a consequence of known work and not a result of ours. For open networks with a fixed arrival rate it is in the proof of Theorem 3 of Boxma, Rinnooy Kan and van Vliet (1990), and it rests on a convexity theorem of Dyer and Proll (1977). So the averaged model can be solved exactly. One can use single moves, or run the rule at a fixed rate and search over the rate. In the closed network the allocation found in this way loses less than $`1/\sqrt N`$ of the best throughput. As in item 8, we could not read Whitt (1984), so we make no claim that this last step is new ([section 13](proof.md#13-theorem-k-in-the-averaged-model-single-moves-are-enough)).

**11. Averaged model: the rule reaches at least 0.7 of the best.** In the averaged model the rule alone, without any later moves, always reaches at least 0.7 of the best rate. The proof has finite parts that a computer does in exact fractions. In the averaged model this constant cannot be raised above $`3000/3169=0.9467`$. By item 10 one does not need this to solve the averaged model; it says how well one natural rule does there ([section 14](proof.md#14-theorem-l-greedy-reaches-at-least-07-in-the-averaged-model)). For closed networks $`1/2`$ stays the constant that is proved.

There is one consequence for closed networks, for a different rule: add machines one at a time where the rate of the averaged model rises most. The allocation that this averaged-model rule reaches has at least $`0.7\,(1-1/\sqrt N)`$ of the best throughput of the closed network. The factor is more than one half from 13 jobs on. (Found by the referee and read by one other AI session only.)

**12. Closed networks with at most four jobs: single moves are enough.** With $`N\le4`$ an allocation that no single move improves is best, for any number of stations and machines and all workloads. So the rule followed by improving single moves always ends at a best allocation. One and two jobs are easy. The main step compares a station with *one* machine and a station with several: when no single move helps, the stations with more than one machine are the heaviest ones. Shanthikumar and Yao (1988, abstract) state a related fact for *best* allocations: they give more machines to stations with a higher workload ([section 15](proof.md#15-theorem-p-closed-networks-with-at-most-four-jobs)).

**13. Closed networks with five jobs or more: single moves can stop too early.** For every $`N`$ from 5 to 40 there is a network with four stations in which the rule itself ends at an allocation that every single move makes worse and that is not best (exact calculations). For all large $`N`$ there is a network with four stations that has such an allocation; whether the rule ends there is not said, and we have no number from which "large" begins. The same is true for every number of stations from four on, and the examples go up to $`N=200`$. (These two extensions were found by the referee and read by one other AI session only.) For three stations and at least five jobs the question is open ([section 16](proof.md#16-theorem-q-from-five-jobs-on-single-moves-can-stop-too-early)).

An example to recompute: five jobs, four stations with workloads 0.37, 1, 1 and 1.824, ten machines.

| Allocation | Throughput | |
|---|---|---|
| (2,2,2,4) | 2268028972059000/2063906701614979 = 1.098901 | the rule ends here |
| (1,2,3,4) or (1,3,2,4) | 1.098675 | the best of the twelve single moves |
| (1,3,3,3) | 11603948273569500/10559155596705131 = 1.098947 | better |

The difference is 0.004 % of the throughput. The largest loss we found for an allocation that no single move improves is 0.18 % (26 jobs). All these examples need workloads that are almost tied, and none turned up in large searches over random networks. So this has no practical weight. It answers a yes-or-no question about the method.

### The charging-station example

Deng, Gupta and Shroff use the rule to place chargers for shared electric vehicles, with a price for each charger. Take their model with two stations and five vehicles. Customers arrive at each station at rate 10, a trip takes 1/3 on average, charging takes 1/2 on average, and a charger costs 1/3. (These are our units, see [section 4 of the proofs](proof.md#4-theorem-c-a-price-per-server-and-stopping-when-the-profit-no-longer-rises).)

| Chargers | Profit |
|---|---|
| (1,1), where the rule stops | 72770401/84519786 = 0.861 |
| (2,2), the best | 429954332/417018351 = 1.031 |

One more charger at either station lowers the profit, so the rule stops. Two more raise it. This does not agree with Theorem 9 of the arXiv version, which says that the rule with this stopping test is optimal for two stations. The statement for each fixed number of chargers is not affected. We did not read the journal version ([doi:10.1016/j.ifacsc.2022.100210](https://doi.org/10.1016/j.ifacsc.2022.100210)), which may differ.

## Why it works

*Comparing two allocations.* If two allocations differ at some stations only, one looks at the ratio of their weights for $`s`$ jobs at those stations. If this ratio rises with $`s`$, one allocation has the higher throughput, whatever the other stations do. This tool goes back to the likelihood-ratio arguments of Shanthikumar and Yao.

*Few jobs.* In the example with three jobs, the rule must place the fifth machine. (1,1,3) beats (1,2,2) by only 0.03 %, so the rule makes the slowest station a three. With the sixth machine the balance tips, but the rule cannot go back.

*Many jobs.* With very many jobs only the bottlenecks count, that is, the stations with the least capacity for their workload. The rule always serves a bottleneck. The finer choice between bottlenecks comes down to an inequality for the classical Erlang loss formula.

*The loss of 1/19, and a little more.* One light station competes with many equal heavy ones. At one moment a second machine at the light station is better by a hair (2.46874 against 2.46822). The rule takes it, and one heavy station then stays one machine short. For the 5.33 % of item 9 there are two kinds of heavy stations. The heavier kind is again left one machine short, and its workload can be chosen a little larger.

*At least half.* Suppose the rule ended below half of the best. Then at some step it gave a machine to a station that is less than half busy. In the network of that moment some other station holds, on average, more than twice as many jobs as it has busy machines. Moving the machine there would have been a strict gain, so the rule would not have made that step. The hard part is to show the gain for all networks at once. Only the two stations matter for this.

*Single moves.* A third machine at one station and a second machine at another are in use together only if there are at least five jobs. With at most four jobs the effects of extra machines therefore nearly add up, and that is enough for the proof. With five jobs or more one can balance four stations so finely that two different allocations are both slightly better than everything one move away from them, and the worse of the two is a trap.

## What is open

* Any constant above $`1/2`$ in item 4. The best constant lies between $`1/2`$ and $`3000/3169=0.9467`$. The method used here cannot give more than $`1/2`$.
* The exact supremum of the loss. It is at least $`169/3169`$ and at most $`1/2`$.
* The best constant in the averaged model. There it lies between 0.7 and $`3000/3169`$.
* Are single moves enough with three stations and five jobs or more? And do the examples of item 13 exist for every number of jobs above 200?
* An explicit $`N_0`$ in item 2. (This is the number of jobs from which on the rule is optimal.)

See [CONJECTURES.md](CONJECTURES.md) for numerical hints.

## Credit

* **The rule, the theorem for two stations and the conjecture** are due to Shanthikumar and Yao (1988). They also showed that a best allocation gives more machines to stations with a higher workload (abstract).
* **The comparison lemma** is a version of their likelihood-ratio and log-concavity arguments (1986, 1988).
* **Throughput is concave in the number of jobs**, also with several machines per station: Shanthikumar and Yao (*Mathematics of Operations Research*, 1988). We give a proof only to be complete.
* **Replacing a closed network by an open one with the same average number of jobs** is the fixed-population-mean method, formalised by W. Whitt (1984, not read by us). The comparison of a closed station with an open one uses the log-concave ordering of Whitt (1985).
* **Throughput bounds for closed networks**, on which the simpler rule in item 4 rests, are classical (Zahorjan, Sevcik, Eager and Galler 1982, and others).
* **The charging-station model** is due to Y. Deng, A. Gupta and N. B. Shroff.
* **Convexity in the number of machines.** That the mean number of jobs in an M/M/c queue is convex in the number of servers was conjectured by A. J. Rolfe (*Management Science* 17, 1971, 656–658) and proved by M. E. Dyer and L. G. Proll (*Management Science* 23, 1977, 1019–1022).
* **Open networks with a fixed arrival rate.** O. J. Boxma, A. H. G. Rinnooy Kan and M. van Vliet proved that adding servers one at a time where they help most is optimal. Their exchange argument also gives our statement about single moves in item 10 (*European Journal of Operational Research* 45, 1990, 47–54; the second half is our reading of their proof). Marginal analysis for discrete allocation goes back to B. Fox (*Management Science* 13, 1966, 210–216).
* **Ratios for greedy algorithms.** J. B. G. Frenk, M. Labbé, M. van Vliet and S. Zhang proved ratios of 2 and 3/2 for improved greedy algorithms that minimise server cost under a target on work in process (*Operations Research* 42, 1994, 523–530). Our 0.7 in the averaged model concerns the rate reached with a fixed number of servers.
* **Best allocations in closed networks.** Y. Dallery and K. E. Stecke derived properties of optimal server and workload allocations in closed networks (*Operations Research* 38, 1990, 694–703).
* **Local search in a related problem.** For dock allocation in bike sharing, D. Freund, S. G. Henderson and D. B. Shmoys proved that local search is exact (*Operations Research* 70, 2022, 2715–2731, [arXiv 1611.09304](https://arxiv.org/abs/1611.09304)).

We found no earlier proof or counterexample in the works citing the 1988 paper, screened by title and abstract, as of 24 December 2026. This does not show that none exists. We found no earlier performance guarantee for greedy or local search in this problem as of 24 December 2026. We found no earlier worst-case example for greedy and no earlier statement on whether single-server moves suffice in closed networks, as of 24 December 2026. We could read only the abstract of Dallery and Stecke (1990), and that paper is the most likely one to contain something on items 12 and 13. Texts we did not read: Whitt (1984), the 1988 paper itself in full, Chen and Yao (2001), Buzacott and Shanthikumar (1993), Dallery and Stecke (1990) in full, the journal version of Deng, Gupta and Shroff, and some others. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* These are statements about a mathematical model. They are not advice for factories or for charging companies.
* "Right for many jobs" holds with the workloads and the number of machines fixed. We give no number of jobs from which on it holds.
* The examples in item 13 are about whether a method is exact. The losses are tiny and need near-ties, and they have no practical weight.
* The proof steps that deserve most doubt are listed at the top of [proof.md](proof.md).

## Who did what

* An AI agent (Claude) wrote the statements, the proofs in sections 1 to 6 and most programs for them.
* One fresh AI referee (Claude) read them. The [report](audit/AUDIT.md) is published here in an edited form.
* The referee also wrote sections 7 to 9 (two stations, equal workloads, three stations with seven machines). One other AI session checked sections 7 and 8 by hand, and section 9 by an exact program and by reading.
* The AI session that built this page read sections 7 to 9 again with new programs. It closed a small gap in section 8, marked there. No referee has read that paragraph.
* Later an AI agent (Claude) wrote sections 10 and 11 (items 4 and 8) and the first version of their programs. One fresh AI referee (Claude) read them. The [second report](audit/AUDIT-half.md) is published here in an edited form.
* The AI session that added this part to the page wrote out section 10.10 (the simpler rule, from the audit of prior work) and one paragraph of section 11, and the programs `check_half_failing_networks.py` and `check_three_rules.py`. No referee has read these.
* Last, an AI agent (Claude) wrote sections 12 to 16 (items 9 to 13) and the first version of most of their programs. One fresh AI referee (Claude) read them. The [third report](audit/AUDIT-better-constant.md) is published here in an edited form.
* That referee also found three additions: the consequence for closed networks in item 11, and in item 13 the step to more than four stations and the examples with 41 to 200 jobs. The AI session that added this part to the page read the arguments and wrote its own programs for them (`check_local_optimum_extensions.py`, `local_optimum_certificate_41_200.py`). No referee has read these programs or the closing remark of section 16.
* Separate AI audits looked for prior work, one for each part.
* No human has read the proofs, old or new. They have not been re-checked on our other machine yet.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3.10 or newer and a C++17 compiler, no Python packages, no network, and takes about three minutes on our machine. `bash verify.sh full` takes five to six minutes. It also runs five programs that need the Python packages `mpmath` and `sympy`, and all examples of item 13 from 41 to 200 jobs; the default mode runs only the one with 200 jobs. Both modes print their running time.

| Statement | Programs in `checks/` |
|---|---|
| Smallest example, both throughputs from the balance equations | `check_smallest_example.py`; `draw_picture.py` draws the picture |
| Table, $`N=3`$ to 59 | `check_table_convolution.py`, `check_table_states.py`; `check_markov_chain.py` for $`N=3,4,5`$ |
| Family $`N\ge60`$ | `family_certificate.py`, `family_certificate_3.py`; `family_certificate_2.py` (only in the full mode) |
| Many jobs (examples; the proof is on paper) | `check_fixed_workloads_1.py`, `check_fixed_workloads_2.py` |
| Three stations, seven machines (examples) | `check_fixed_servers.py`, `check_section_9.py` |
| Loss 1/19, the constants | `check_limit_constants.py`, `check_limit_constants_2.py` |
| 101 stations, loss 4.0936 % | `check_large_loss_exact.py`, `check_large_loss_direct.cpp` |
| Three stations, loss 0.71 % | `check_three_station_loss.py` |
| Two stations; equal workloads (tests) | `check_two_centres.py`, `check_sections_7_8.py` |
| Price for each machine | `check_cost_1.py`, `check_cost_2.py` |
| Charging stations | `check_charging_price.py`, `check_charging_price_2.py` |
| Averaged model (test) | `check_averaged_model.py` |
| At least half: the finite part, 2 to 39 machines at one station | `check_half_pairs_exact.py` (exact fractions), `check_half_pairs_float.py` |
| At least half: numerical facts in the rest of the proof | `check_half_constants.py`; `check_half_sections.py` (test) |
| At least half: the steps of the proof (tests) | `check_half_end_to_end.py`; `check_half_failing_networks.py`, on networks where the rule is not optimal |
| Closed against averaged, the changed rule (tests) | `check_open_comparison.py`, `check_three_rules.py` |
| Loss 169/3169: the inequalities in the proof | `two_classes_certificate_1.py`; `two_classes_certificate_2.py` (only in the full mode) |
| Averaged model, at least 0.7: the finite part | `averaged_model_certificate.py` (complete, exact fractions); `check_averaged_model_0_7.py` (only in the full mode; interval arithmetic; for an allocation with $`c`$ machines at a station it goes only up to $`2c+11`$ machines in the best one, and larger numbers are covered by the first program only) |
| Averaged model, no constant above 3000/3169 (test) | `check_averaged_upper_bound.py` |
| At most four jobs (tests; the proof is on paper) | `check_four_jobs.py` (random networks, not tuned to ties); `check_four_jobs_algebra.py` (only in the full mode) |
| Five to 40 jobs, single moves stop too early | `local_optimum_certificate_1.py`, `local_optimum_certificate_2.py`, with [this table](checks/table_local_optima_N5_40.txt) |
| The same for 41 to 200 jobs | `local_optimum_certificate_41_200.py`, with [this table](checks/table_local_optima_N41_200.txt) |
| The same for many jobs, the expansion in the proof (test) | `check_local_optimum_expansion.py` (only in the full mode) |
| The example with loss 0.18 % | `check_local_optimum_loss_1.py`, `check_local_optimum_loss_2.py` |
| More than four stations; the factor in item 11 (tests) | `check_local_optimum_extensions.py` |

Programs in the same row share no code, except that `draw_picture.py` uses the numbers of the first program. The script also changes statements and certificates on purpose and makes sure that the programs reject them.
