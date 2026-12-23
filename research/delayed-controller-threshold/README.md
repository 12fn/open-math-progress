# When does a controller with a delay run past its goal?

> **Checking status (23 December 2026): AI-generated, read line by line by two AI referees in separate sessions, no human review.** The proofs were written by an AI agent (Claude). The first referee followed every step, certified the computer part again with another method and asked for seven corrections: one remark was false as literally stated, the other six were wording and scope. The second worked on another machine with programs of its own and asked for ten small ones. Neither found an error in a proof. All corrections are applied. A further AI session then refereed a paper version of this text and read this page; it found no error in a proof, and its small corrections to the page are applied too. **Writer and referees are the same model family, so this is not a vendor-independent check.** Nothing here is in Lean.

**Conjecture 3.3 of Kimura, Kuma, Liu, Matsui, Yamamoto and Yang is true in all three parts, for every $`\beta\ge1`$: there is a sharp threshold for the gain, above it the controller overshoots and up to it the controller never does.**

**Links:** [proof](proof.md) · [crossing time near the threshold](crossing-time.md) · [prior work and credit](PRIOR_WORK.md) · [open points](CONJECTURES.md) · [first referee's report](audit/AUDIT.md) · [summary of the second reading](audit/SECOND-READING.md)

## In plain words

A controller drives something to a goal: a press moves towards a set position, a heater warms a room. It measures how far there is still to go and sets the speed. The *gain* says how strongly it reacts.

Now suppose the measurement arrives late. The controller reacts to what it measured one delay ago. Close to the goal it still sees the larger distance from before, so it moves too fast. If the gain is too strong, it runs past the goal. This is called *overshoot*.

The authors studied such a controller for presses that straighten metal parts. Its speed is the gain times a power $`\beta`$ of the distance it last saw. Their Conjecture 3.3 says, for every $`\beta\ge1`$:

* **(i) and (ii)** There is one critical gain $`g(\beta)`$. Above it the controller passes the goal once and stays beyond it. At $`g(\beta)`$ and below, it comes closer and closer and never arrives.
* **(iii)** With a larger gain the controller is ahead at every moment. And if two controllers run at their own critical gains, the one with the larger $`\beta`$ is ahead at every moment.

They found this in simulations and proved the first statement of (iii) up to time 2. All of it is true.

**What the threshold means here.** It belongs to one given start: the system rests at its starting point before time 0. It is not an oscillation threshold in the classical sense. For $`\beta>1`$ the equation always has *some* solution that approaches the goal without passing it, whatever the gain (Olach 2004).

## The model and the threshold

```math
u(t)=wt\quad(0\le t\le1),\qquad u'(t)=w\,\lvert1-u(t-1)\rvert^\beta\quad(t>1).
```

Here $`u`$ is the position, 0 the start, 1 the goal, and $`w`$ the gain. Time is scaled so that the delay is 1.

| $`\beta`$ | critical gain $`g(\beta)`$ | $`\beta/(\beta+1)`$ | difference |
|---|---|---|---|
| 1 | 0.367879441171 (= $`1/\mathrm e`$) | 0.5 | 0.132 |
| 1.2 | 0.503302544063 | 0.5454… | 0.0422 |
| 1.5 | 0.584309262453 | 0.6 | 0.0157 |
| 2 | 0.662924181547 | 0.6666… | 0.00374 |
| 2.5 | 0.713356004847 | 0.7142… | 0.000930 |
| 3 | 0.749773456616 | 0.75 | 0.000227 |
| 4 | 0.799987804644 | 0.8 | 0.0000122 |
| 6 | 0.857142832938 | 0.8571… | 0.0000000242 |
| 10 | 0.909090909090880 | 0.9090… | $`2.87\cdot10^{-14}`$ |

The values are cut off, not rounded. More digits are in [certify_dde.log](checks/certify_dde.log). The value for $`\beta=1`$ is classical.

**A small example.** Take $`\beta=1`$ and the gain $`w=1/2`$, which is above $`1/\mathrm e`$. At time 1 the position is $`1/2`$. Then $`u'(t)=\frac12(1-u(t-1))`$ gives $`u(2)=\frac12+\frac12\cdot\frac34=\frac78`$ and $`u(3)=\frac78+\frac12\cdot\frac7{24}=\frac{49}{48}`$. The goal 1 is passed shortly before time 3. With the gain $`1/3`$, below $`1/\mathrm e`$, it is never passed.

**So the critical gain is almost exactly $`\beta/(\beta+1)`$.** For $`\beta\ge2`$

```math
0<\frac{\beta}{\beta+1}-g(\beta)<(\beta+1)^{-(\beta+3)}.
```

The authors give the practical estimate $`1-0.79\,\beta^{-0.94}`$, a regression for $`\beta\in[4,100]`$. The formula above comes with a proved error bound.

## Exact statements

Proofs are in [proof.md](proof.md). The paper states the conjecture for gains in $`(0,1)`$. We prove it for all $`w>0`$, which is slightly more.

* **Conjecture 3.3 (Theorems 1, 2, 3).** For every $`\beta\ge1`$ there is a unique $`g(\beta)`$, with $`1/\mathrm e\le g(\beta)<\beta/(\beta+1)`$, such that:
  * for $`w>g(\beta)`$ there is one time $`T^*`$ with $`u<1`$ before and $`u>1`$ after it;
  * for $`0<w\le g(\beta)`$, $`u<1`$ for ever and $`u\to1`$;
  * $`w<\tilde w`$ implies $`u_w(t)<u_{\tilde w}(t)`$ for all $`t>0`$, also after the overshoot;
  * $`\beta<\tilde\beta`$ implies that $`u`$ at the threshold is smaller for $`\beta`$ than for $`\tilde\beta`$, for all $`t>0`$. So $`g`$ is strictly increasing.
* **Three regimes (Theorem 4), $`\beta>1`$.** Above $`g`$: overshoot. At $`g`$: $`-\log(1-u)=\beta^t(P(t)+o(1))`$ with a positive function $`P`$ of period 1. Below $`g`$: $`1-u\sim((\beta-1)wt)^{-1/(\beta-1)}`$, much slower. The threshold $`g`$ is continuous. The scale $`\beta^t`$ was known; we found the sharp form at the threshold in no work that we read, but two papers that may contain it are unread.
* **Error bound (Theorem 7).** The bound above for $`\beta\ge2`$, on paper. The ratio of its two sides tends to 1. By computer it also holds on $`[3/2,2]`$, and with an extra factor 2.2 on $`[1,3/2]`$.
* **Other feedback laws (Theorem 8).** A threshold and the order in the gain exist for every continuous non-decreasing feedback $`F`$ with $`F(0)=0`$ and $`F>0`$ elsewhere, and every continuous, positive, non-increasing history of $`1-u`$. The threshold can be 0 when $`F`$ is steep at 0, for example a power below 1.
* **That last hypothesis cannot be dropped (Proposition 9).** For $`\beta=2`$ and a history with a short spike, the gain $`5/3`$ overshoots, $`14/5`$ does not, and 4 does again.
* **Crossing time ([crossing-time.md](crossing-time.md)).** Just above the threshold, $`T^*(w)`$ grows only like $`\log_\beta\log\frac1{w-g}`$.

**Parts that rest on a computer:**

| Statement | Program here | Checked again |
|---|---|---|
| Error bound on $`[3/2,2]`$ and $`[1,3/2]`$ | [certify_bound.py](checks/certify_bound.py), rigorous | by the first referee with step functions ([env.cpp](audit/env.cpp)), by the second with convexity |
| $`P`$ is not constant for $`\beta=6`$ | [check_threshold.py](checks/check_threshold.py), rigorous | by both referees, without rigorous error bounds |
| The spiked history | [check_history.py](checks/check_history.py), exact | by both referees, exact |
| The digits of $`g`$ | [certify_dde.py](checks/certify_dde.py), rigorous | by both referees; for $`\beta=2,3`$ also [exact.py](checks/exact.py), exact, 18 digits |

The conjecture itself needs no computer.

## Why it works

**The idea to take away: compare two controllers at the same height, not at the same time.**

Take two gains, $`w_1<w_2`$, and let $`v=1-u`$ be the distance still to go. It falls from 1. We want the second controller to be ahead at every moment. Comparing at equal times soon gets stuck. If the second is ahead, it saw a smaller distance one delay ago, so its delayed signal tells it to go slower. The larger gain and the smaller signal work against each other. After time 2 it is not clear which one wins.

So ask another question. *When each of the two passes the same height $`x`$, which one is faster?*

At the start both see the distance 1, so the second is faster. Suppose there is a first height $`x_0`$ at which the speeds are equal. Above $`x_0`$ the second was always faster. So it needed less time between any two heights above $`x_0`$.

Now look back one delay from the moment each of them passes $`x_0`$. The first was then at some height $`y`$, and needed exactly one time unit from $`y`$ to $`x_0`$. The second needs less than one time unit for the same stretch. So one time unit before it passes $`x_0`$, it was still at $`y`$ or higher. **At equal height, the faster one saw at least as large a distance.** Its signal is at least as strong, and its gain is larger. So it is strictly faster at $`x_0`$ too, a contradiction.

So the second is faster at every height, and it reaches every height earlier. That is the order in time. It carries over past the goal as well. Only a few properties are used: the feedback grows with the distance, and the distance did not grow before time 0. That is why the proof covers general feedback, and why the order can fail for a history with a spike.

**The rest of the conjecture.** The gains that overshoot form an interval without its left end, because a crossing always has positive speed. That gives the threshold. For the order in $`\beta`$, look at the rate $`q=-v'/v`$. The threshold solution has the largest rate that solves a certain fixed-point equation. The equation is visibly increasing in $`\beta`$, so its largest solution is too.

## Credit

* **The problem, the model and the conjecture** are from Masato Kimura, Hirotaka Kuma, Yikan Liu, Kazunori Matsui, Masahiro Yamamoto and Zhenxing Yang, *Threshold dynamics in time-delay systems: polynomial β-control in a pressing process and connections to blow-up*, [International Journal of Dynamics and Control 14 (2026)](https://doi.org/10.1007/s40435-026-02011-6), [arXiv:2508.07268](https://arxiv.org/abs/2508.07268). They proved the order in the gain for $`0<t\le2`$ (Proposition 3.4), and that the goal is passed at most once (Theorem 3.2).
* **Known before:** the value $`1/\mathrm e`$ for $`\beta=1`$ (see Győri and Ladas 1991), and the double-exponential scale of decay ([Olach 2004](http://dml.cz/dmlcz/120603); [Tang 2002](https://doi.org/10.1112/s0024610701002678), known to us only from quotations).
* **A Lean version** of parts of the paper exists in Google DeepMind's formal-papers-2025. It was written by an AI. By its description it leaves Conjecture 3.3 as a hypothesis.
* **Who did what here.** An AI agent (Claude) wrote the proofs. The first AI referee (Claude) also wrote Theorem X on the crossing time. The second (Claude) contributed the explicit formula after it. A separate AI audit looked for prior work. An AI session built this page and wrote exact.py. No human has read any of it.

**We found no earlier proof.** The search was limited, and two papers that could bear on the decay at the threshold were not read. Details are in [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* **This is not advice for tuning a real controller.** The model leaves out saturation (a maximal speed), noise, and a delay that varies. The authors discuss the last point and treat a speed limit separately.
* Time is scaled by the delay and position by the distance to the goal. For delay $`\tau`$, distance $`\ell`$ and initial speed $`v_0`$ the gain is $`w=\tau v_0/\ell`$.
* The threshold is for a system at rest before time 0. Another history has another threshold, or none.
* At and below the threshold the goal is approached but never reached. Below it the approach is slow for $`\beta>1`$.
* The second referee did not check three things: the text of the paper, prior work, and the programs that need python-flint in their original form. That package was missing there, so two of them ran with a stand-in and the others were only read. See the [summary](audit/SECOND-READING.md).

## Running the checks

From this folder, run `bash verify.sh`. It takes 4 to 7 minutes, one job at a time, and uses no network. It needs g++ and Python 3 with python-flint; three checks also need numpy. `bash verify.sh full` adds the first referee's other programs, 12 to 18 minutes in all.

| Command | What it checks |
|---|---|
| `python3 checks/exact.py` | $`g(2)`$ and $`g(3)`$ to 18 digits in exact fractions, with the standard library only. Then an illustration of the crossing time. |
| `python3 checks/certify_dde.py` | The eight thresholds, in ball arithmetic, straight from the delay equation |
| `python3 checks/certify_bound.py` | The error bound on $`[1,2]`$, 900 cells, and an exact test of the integrator |
| `python3 checks/check_history.py` | The spiked history, exact |
| `python3 checks/check_threshold.py` | The order in $`\beta`$ at sample times, $`P`$ for $`\beta=6`$, and the constants of Theorem 7 |
| `python3 checks/check_claims.py`, `check_general.py`, `explore_fixedpoint.py`, `variation.py` | Floating-point tests of the theorems, and the search that first gave the numbers. No proof uses them. |
| `audit/env.cpp`, `audit/prop9.py` | The first referee's own check of the error bound and of the spiked history |
| `audit/my.cpp`, `t1.cpp` to `t4.cpp`, `gen.py` | The first referee's other tests, in floating point (mode `full`) |

`verify.sh` also feeds in altered statements that must be rejected: thresholds moved by $`10^{-15}`$, an error bound with too small a constant at $`\beta=1.2`$ and at $`\beta=2`$, and an integrator with one wrong sign. The outputs are in the `.log` files next to the programs.
