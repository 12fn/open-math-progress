# Do ant trails settle on the shortest path in every network?

> **Checking status (24 December 2026): AI-generated, each proof read by one AI referee, no human review.** An AI agent (Claude) wrote the proofs. One fresh AI referee (also Claude) read those of (a) to (d) line by line, tested them with separate programs, found no mathematical error and asked for thirteen corrections, mostly of wording. A second fresh referee (also Claude) did the same for (e) and (f), which were added later, and found no error in any step or constant. It read the author's text; the text here has the same constants and steps. All corrections are applied, and no referee has read the corrected text. Two separate AI audits looked for prior work. No human has read this page, there is no Lean proof, and nothing has been re-checked on a second machine yet.

**This page is about a mathematical model, not about real ants.** The model and the question are from S. Garg, K. Shiragur, D. M. Gordon and M. Charikar ([PNAS 2023](https://doi.org/10.1073/pnas.2207959120)). They proved for two parallel paths that the traffic ends up on the better path. From simulations they conjectured the same for general networks. The conjecture has three parts, one for each kind of inflow. **We prove convergence for several large classes of networks. We also give small networks with a pair of opposite edges where, from special starts, each of the three parts fails.** For networks without directed cycles we know no counterexample.

**Links:** [proofs](proof.md) · [proof of (e)](proof-lossy-cycle.md) · [proof of (f)](proof-multiplicative.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [first referee report](audit/AUDIT.md) · [referee report on (e) and (f)](audit/AUDIT-2.md)

## In plain words

Ants walk both ways between two points of a network. At every junction they choose the next edge in proportion to the scent on it. They leave scent where they walk, and in every step a fixed fraction of all scent evaporates. Will the traffic still end up on the best path?

"Best" has two versions. Ants may get lost at the junctions (*leakage*). Then the best path is the one on which most ants survive. Or no ant is lost and the number of ants entering grows with time. Then the best path is the shortest one.

What we show:

* **(a) True if the best path touches the rest of the network only at its two ends.** This holds for every evaporation rate and any number of other paths. It covers a constant inflow with leakage, and an inflow that grows by a constant factor per step. If the inflow grows by a constant amount per step, we also need that the rest of the network has no directed cycle.
* **(b) With constant inflow, true on every network in which each directed cycle loses some ants, if evaporation is slow enough.** The bound for "slow enough" depends on the network, the leakage and the inflow, and it is tiny. By (e) there must be such a bound. For the same networks and every evaporation rate we list all steady states. Only the one on the unique best path is stable.
* **(c) With an inflow that grows by a constant amount and no loss, it can fail when the network contains a pair of edges u→x and x→u.** We give a network with 6 junctions and 7 edges. From suitable starts the shortest path dies out in it, for every evaporation rate.
* **(d) With constant inflow it can fail if a directed cycle loses exactly nothing.**
* **(e) With constant inflow it can also fail if every junction loses ants, but only few.** For every evaporation rate we give a network with 5 junctions and 6 edges where, from suitable starts, the best path dies out. Its only cycle loses ants.
* **(f) With an inflow that grows by a constant factor and no loss, it can also fail, if the factor is close enough to 1.** For every evaporation rate the shortest path can die out in the network of (c), from suitable starts. Only factors close to 1 are covered: for the evaporation in the paper's simulations at most 1.0002, while the paper used 1.1.

**How (b) and (e) fit together.** For fixed losses, slow enough evaporation works. For a fixed evaporation rate, small enough losses can fail.

In (a) and (b) the best path must be unique and must have some scent on every edge at the start.

**How to read (c) to (f) fairly.** The paper says "general graphs", its graphs are directed, it never says "acyclic", and two of its random families have a version with edges both ways. On the other side, it motivates directed edges by ants that are "unlikely to turn around on the trail, so that when an ant leaves a terminal, such as a nest or a food source, its distance from that terminal increases over time" (arXiv version 3). A cycle u→x→u does not fit that picture; a reader may well take networks without loops as intended. On acyclic graphs the conjecture is untouched by these examples. The starts that trap the ants are special: very uneven scent, and in (d), (e) and (f) also ants that are already inside, in unequal groups. From the starting values that the paper simulated we never saw a trap. The paper did not simulate growth by a constant amount.

## The small network

![The network: s to u to d is the short path, u and x are joined by edges in both directions, and s to a to b to d is the long path.](network.svg)

The short path is s→u→d. The long one is s→a→b→d. The edges u→x and x→u form a small side loop.

**An example.** Half of the scent evaporates per step ($`\delta=0.5`$). At step $`t`$, $`1+0.01\,t`$ ants enter at each end. No ants are inside at the start. The scent at the start, in the scaled units of the proofs, is 1 on each edge of the short path, 2 on each edge of the long path and $`10^{30}`$ on the two edges between u and x. The table shows which share of the scent at s lies on the short path. By symmetry the share at d is the same.

| Step | with the pair u→x, x→u | without the pair |
|---|---|---|
| 0 | 0.333 | 0.333 |
| 10 | 0.045 | 0.385 |
| 100 | $`4.4\cdot10^{-13}`$ | 0.412 |
| 1,000 | $`2.1\cdot10^{-13}`$ | 0.490 |
| 10,000 | $`1.8\cdot10^{-14}`$ | 0.589 |
| 100,000 | $`8.6\cdot10^{-23}`$ | 0.683 |
| 1,000,000 | $`7.3\cdot10^{-104}`$ | 0.763 |
| 100,000,000 | not computed | 0.876 |

With the pair, the short path dies out. This is proved: interval arithmetic takes the start to step 4060, and a lemma covers all later times. Without the pair, result (a) applies and the share tends to 1, but very slowly. The numbers in the table are floating point.

## Why the trap works

One group of ants walks from s towards d, and one from d towards s. Suppose that a group of each kind sits at u at every even step, and that both are at x at every odd step. All other edges at u carry little scent, so both groups keep going around the small loop. Each passage renews the scent on the loop, which keeps them there.

Now look at the edge s→u. At s the long path has almost all the scent. Traffic there is about equal in both directions, so the ants that set out from s replace about half of what evaporates on each edge at s. The other half has to come from ants walking towards s.

On the edge s→u these are the ants at u. At even steps the group is there. It alone replaces all that evaporates, so together with the ants from s the scent grows, by half of what evaporates. At odd steps the group is at x. Then nobody replaces the second half, and the scent shrinks by that amount. Let $`\varepsilon=1-\delta`$ be the fraction that evaporates per step. The scent on s→u is multiplied by about

```math
\Bigl(1+\frac\varepsilon2\Bigr)\Bigl(1-\frac\varepsilon2\Bigr)=1-\frac{(1-\delta)^2}4
```

every two steps. Growing by a fraction and then shrinking by the same fraction leaves less than before. The edge u→d loses in the same way. On the long path ants arrive from the other side at every step, so nothing is lost.

So the short path loses because the ants that could keep it alive arrive in bursts. The groups in the loop keep their size, since no ant is lost and very few leave along the fading path.

**What if ants get lost in the loop?** Then the groups shrink, and the scent on the loop fades with them. In a race between two fading trails, the faster one loses. If the loop loses only few ants, the short path still fades faster than the loop, and the trap holds for ever. That is result (e). If the loop loses more than the short path does, this trap ends. For slow enough evaporation that is always so, because the short path then fades only by about $`(1-\delta)^2/4`$ in two steps.

**What if the inflow grows by a factor?** Then the groups keep their size, but they become a smaller and smaller part of the colony. That works like a loss in the loop. With slow growth the short path fades faster: result (f).

## Exact statements

**How the source uses $`\delta`$.** The scent follows $`p(t+1)=\delta\,(p(t)+\text{flows})`$. So $`\delta`$ is the fraction that **remains** after each step. A $`\delta`$ near 1 means slow evaporation.

**The conjecture** (Conjecture 1 in PNAS): "The provable convergence results in Theorems 1 and 2 hold for general graphs." Theorem 1 has constant inflow and leakage. Theorem 2 has no leakage and an inflow that grows by a factor (*multiplicative*) or by a fixed amount $`\alpha`$ per step (*additive*).

**Short answer.** Read for all directed graphs, including those with directed cycles, each of the three parts fails for every $`\delta`$, on some graph with a directed cycle and from special starts:

* *Additive growth* fails for every $`\alpha>0`$ (I1).
* *Constant inflow* fails if a directed cycle has exactly zero leakage (J), and also if every interior vertex loses ants, but only few (L). It is proved when the best path meets the rest only at s and d (every $`\delta`$), and for $`\delta`$ near 1, depending on graph, leakage and inflow, when every directed cycle loses something.
* *Multiplicative growth* fails for growth factors close enough to 1 (N). It is proved, for every factor, when the shortest path meets the rest only at s and d.

For acyclic graphs we know no counterexample to any part.

In the table, $`P^*`$ is the best path. In all positive results it is unique and every edge of it has positive scent at the start. "Converges" means: at every junction of $`P^*`$ the share of the scent on $`P^*`$ tends to 1, in both directions. That is the meaning in the paper's proofs.

| Result | Inflow | Condition on the network | $`\delta`$ | Statement |
|---|---|---|---|---|
| [E1](proof.md) | constant | $`P^*`$ meets the rest only at s and d | every | converges |
| E4 | multiplicative growth, no loss | $`P^*`$ meets the rest only at s and d | every | converges; a corollary of E1 by rescaling |
| F1 | additive growth, no loss on $`P^*`$ | $`P^*`$ meets the rest only at s and d, and the rest is acyclic | every | converges |
| D | constant | every directed cycle loses something | near 1, depending on the graph, leakage and inflow | converges |
| A, B | constant | every directed cycle loses something | every | list of all steady states; only the one on $`P^*`$ is stable |
| I1, I2 | additive growth, no loss | the network drawn above | every | convergence fails for an open set of starts, and for some starts without ants inside (graph with a directed cycle) |
| J | constant | the network drawn above, with exactly no loss at u and x | every | convergence fails for an open set of starts |
| [L](proof-lossy-cycle.md) | constant | s→v→d, s→w→d, v→x→v; every interior vertex loses ants, at most $`(1-\delta)^2/12`$ at v and x and $`(1-\delta)^2/10`$ at w | every | convergence fails for an open set of starts |
| [N](proof-multiplicative.md) | multiplicative growth, no loss, factor $`A`$ close to 1: $`1<A\le1+(1-\delta)^2/48`$ if $`f=b`$ | the network drawn above (graph with a directed cycle) | every | convergence fails for an open set of starts |

L does not contradict D: in D the losses are fixed first, in L $`\delta`$ is. L and N do not contradict B: the state they end in is unstable, but that only means that some nearby starts leave it.

**What the bad starts look like.**

* **I1:** an open set of starts, explicit constants; some ants are inside at time 0, the shortest path starts with very little pheromone, and the longer path must start with a great deal unless $`f_0`$ and $`b_0`$ are large compared with $`\alpha`$. (These are the inflows at time 0 at s and d. The result holds for every $`\alpha>0`$.)
* **I2:** no ants inside at time 0, and $`\alpha`$ small compared with $`f_0=b_0`$. The cycle edges start with very much pheromone (in simulations of this start about $`10^{10}`$ to $`10^{13}`$ times the rest was needed for $`\delta`$ from 0.1 to 0.5 and small $`\alpha`$). With the paper's own starting values (no ants inside, pheromone 1 or uniform in (0,1)) we never saw a trap.
* **J:** as I1, with the extra conditions listed in the proof. The other path must lose very little.
* **L:** ants are inside at time 0, and more of them are in the cycle at even steps than at odd steps (or the reverse). The best path starts with very little pheromone. For $`\delta=0.5`$ the simplest example loses about 2.1 percent at v and x and 2.5 percent at w, and the best path starts with $`5.7\cdot10^{-7}`$ times the pheromone on the cycle. In our runs the best path recovers if the ants are split evenly between v and x.
* **N:** as L; for $`\delta=0.5`$ the simplest example has $`A=1.0052`$. If $`f\ne b`$ the bound on $`A`$ is closer to 1.

**One more model.** Section C of the proofs treats a version in continuous time, on all graphs with lossy cycles. It is not the authors' model.

## What the simulations say

These are numbers in floating point. They are evidence, not proof.

**A slow fall is not a trap.** The share of the best path can fall for a very long time and then recover. The referee saw it fall to $`10^{-187}`$ and come back. In our own runs one start of the paper's kind fell until about step 30 million. So our programs never count "still falling" as a result, in either direction.

* **Constant inflow, lossy cycles:** 620,000 random networks and starts, 200,000 of them acyclic. All converged. Structured starts do fail, see result L. So these runs show that failures are rare among random starts, not that there are none.
* **Multiplicative growth:** 59,930 of 60,000 random runs converged. In the other 70 the share was still rising. Structured starts do fail, see result N. With $`\delta=0.9`$ and the paper's factor 1.1, a start of that kind recovered.
* **Additive growth, random networks, many with cycles:** 1,500 runs. Most were unfinished after 100,000 steps, because convergence is so slow. In 13 the share fell at some stage, all on networks with directed cycles. We followed these to 30 million steps. In 2 it collapsed, to below $`10^{-190}`$. (The program never lets pheromone fall below $`10^{-280}`$. Without this floor, in quadruple precision, the two runs end at about $`10^{-257}`$ and $`10^{-703}`$.) In 8 it had stopped falling. In 3 it was still falling, more and more slowly, and we draw no conclusion from those.
* **Additive growth, acyclic networks:** 4,000 runs. In 8 the share fell at some stage. Followed to 30 million steps, all 8 turned upward.
* **The network above from ordinary starts:** 3,600 runs with no ants inside, with scent 1 everywhere, or uniform in (0,1), or scaled scent between 0.1 and 10, for $`\delta=0.1,0.5,0.9`$. None was trapped.
* **The network above from wide starts:** scent spread over more than six powers of ten. Here 1.5 to 3.7 percent of the runs kept a share below $`10^{-6}`$ through the second half of the run. The [open questions](CONJECTURES.md) give the exact ranges.
* **One less extreme start:** the referee found a start with scaled scent between $`1/30`$ and 30 that looks trapped. We reproduced it with our own program. The largest share in each time window falls from $`5\cdot10^{-4}`$ (steps 1,000 to 10,000) to $`2.3\cdot10^{-12}`$ (steps 100 million to 300 million). **This is not proved.**

## Credit

* **The model, the two-path theorems and the conjecture** are due to S. Garg, K. Shiragur, D. M. Gordon and M. Charikar, "Distributed algorithms from arboreal ants for the shortest path problem", PNAS 2023, [doi:10.1073/pnas.2207959120](https://doi.org/10.1073/pnas.2207959120), [arXiv:2011.14722](https://arxiv.org/abs/2011.14722).
* **For two parallel paths our convergence results are theirs.** What we add is the general remainder of the graph, under the hypotheses stated.
* **Not found elsewhere:** the statements (a) beyond two paths, and (b) to (f). The two searches were limited, and several sources could not be opened. See [PRIOR_WORK.md](PRIOR_WORK.md).
* **Ants that go back and forth along one edge** were seen before in simulations of a different model: A. Chandrasekhar, D. M. Gordon and S. Navlakha, Scientific Reports 2018, [doi:10.1038/s41598-018-27160-3](https://doi.org/10.1038/s41598-018-27160-3).

## Limits

* The conjecture for acyclic networks remains **open** in general. Our results cover the cases (a) and (b) only.
* The bound in (b) is so small that it says nothing about the values of $`\delta`$ used in simulations.
* If two best paths tie, neither wins completely. We prove this for constant inflow when the tied paths meet the rest only at s and d (E3).
* In (e) only small losses are covered, and in (f) only growth factors close to 1. The paper's simulations ($`\delta=0.9`$, factor 1.1) lie far outside the range of (f). In both, ants are inside at time 0; we do not treat other starts. We do not know the exact borders.

## Running the checks

From this folder, run `bash verify.sh`. It takes about two minutes on one core. `bash verify.sh full` repeats everything, including all random searches, and takes about half an hour. You need Python 3 with numpy, networkx and mpmath, and a C++ compiler. If one is missing, the script says so and ends with code 77.

| Program in `checks/` | What it checks |
|---|---|
| `cert_I.py`, `cert_full.py` | Two separate programs in interval arithmetic prove the trap for four starts, among them the example above. The second one uses the full model without symmetry. Five planted errors must be noticed. |
| `check_I.py`, `check_I1.py`, `check_llc.py` | The counterexamples, with 60 digits; each inequality of Theorems I1 and J; an exact case in fractions |
| `check_lossy.py` | Result L: the inequalities of the proof in exact fractions, the model with 60 digits for $`\delta=0.8,0.5,0.1`$, and controls that must recover |
| `check_mult.py` | The same for result N, in the original model with growing inflow |
| `check_AB.py`, `tie_spectrum.py` | Steady states, stability and ties |
| `check_C.py`, `check_D2.py`, `check_E.py`, `check_F.py` | The key inequalities behind C, D, E and F on random networks, and the speed in F |
| `altered.py` | 18 altered statements and certificates, which must all be rejected |
| `starts.cpp` | The table above and the starts on the small network |
| `hunt.cpp`, `check_hunt.py`, `check_climb.cpp` | The random searches, an independent program that must agree with them, and 17 slow cases that must recover |
| `check_logs.py`, `followup.sh`, `logs/` | The output of the complete searches, and a check that it says what this page says |

The proofs of E, F, A, B, C, D, I1, I2, J, L and N are on paper. The computer proves only the four certified starts.
