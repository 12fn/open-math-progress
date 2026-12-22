# Sharing power between a transmitter and a relay: outage can rise and then fall

> **Checking status (22 December 2026):** AI-generated, read by two separate AI referees, no human review. The first found no error in the mathematics and asked for corrections about sources and about the size of the effect, all applied. Re-checked on our other machine by a separate AI session, on the corrected text: no error in the mathematics, and one incomplete sentence, now fixed. **Neither referee could open the paper.** Lean and exact rational arithmetic check the counterexamples. The general theorems are proved on paper only.

**A transmitter and a relay share a fixed amount of power. How should they split it so that a transmission fails as rarely as possible?** For one standard model, Wang, Dong, Xu and Tao conjectured in 2015 that the failure probability is *quasiconvex* in the split: as the transmitter's share grows, it may fall and then rise, but it never rises and then falls again. That would justify a simple search (bisection) for the best split. We show that the conjecture is false in general. We also show that it can fail at every level of failure probability, and we give conditions under which it holds.

This is a correction of a mathematical statement, not a design problem. In our examples the effect either occurs where the link is unusable anyway, or is far too small to matter.

**Links:** [proof](proof.md) · [the referee's bound and test](gap-bound.md) · [prior work and credit](PRIOR_WORK.md) · [scope of the Lean proofs](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

A *relay* helps a distant transmitter by receiving its signal, amplifying it and sending it on. This is called *amplify-and-forward* (AF). A *full-duplex* relay receives and sends at the same time, so it also hears some of its own signal, the *residual self-interference*. The receiver gets the direct signal as well as the relayed one. Both of these last links fluctuate at random (*Rayleigh fading*). The link from transmitter to relay is fixed. An *outage* occurs when the signal is too weak, compared with noise and interference, for the chosen data rate.

If you give the transmitter more of the power, the direct path improves and the relayed path changes in a complicated way. The conjecture says that the outage probability has at most one valley, with no hill in between.

**Why a hill can occur.** Suppose that the relay hears the transmitter almost perfectly and that both final links have the same average strength. Sharing the power equally then averages two random links. If the required signal is high compared with the average, averaging hurts, because only a lucky strong link can reach the target. Putting nearly all power on either link is better than sharing. This effect was known for transmitters with two antennas, see [Credit](#credit).

## The main example

Take total power 1, both noise powers 1, and residual interference power equal to the relay's power. Let the squared gain of the link from transmitter to relay be 10,000, let the two final links have mean squared gain 1, and let the required signal quality (threshold) be $`T=2`$.

| Transmitter's share of the power | 0.2 | 0.5 | 0.95 |
|---|---|---|---|
| Outage probability | 0.8912 | **0.9086** | 0.8714 |

The middle value is more than 0.0173 above both others, so the function is not quasiconvex. The referee suggested this example. We enclosed all three values with exact rational arithmetic, and Lean checks them separately.

## Exact statements

The source is Qiang Wang, Yue Dong, Xiaodong Xu and Xiaofeng Tao, [*Outage Probability of Full-Duplex AF Relaying With Processing Delay and Residual Self-Interference*](https://doi.org/10.1109/LCOMM.2015.2411596), *IEEE Communications Letters* 19, no. 5 (2015), 783–786. On p. 785, in §III-C, directly after equation (18), they write

> We conjecture that the objective function is quasi-convex in 0 ≤ q₁ ≤ 1

and give numerical observations as the reason. [PRIOR_WORK.md](PRIOR_WORK.md) says which copy of the paper this was read from.

**The function.** The objective is $`F(q)=\Pr(\gamma<T)`$. Here $`q=q_1`$ is the transmitter's share and $`\gamma`$ is the approximate equivalent signal-to-interference-plus-noise ratio (SINR) of the paper's equation (12). With total power and noise powers equal to one, let

* $`C`$ be the fixed squared gain from transmitter to relay,
* $`D`$ and $`B`$ be the mean squared gains from transmitter to receiver and from relay to receiver,
* $`a(1-q)^b`$ be the residual interference power, with $`a\ge0`$ and $`0\le b\le1`$.

For independent exponential variables $`X,Y`$ of mean one, transmission succeeds exactly when

```math
mX+zY\ge T,\qquad m=Dq,\qquad z=B(1-q)\frac{s-T}{1+s},\qquad s=\frac{Cq}{1+a(1-q)^b}.
```

If $`m,z>0`$ and $`m\ne z`$, this gives

```math
F(q)=1-\frac{m\,e^{-T/m}-z\,e^{-T/z}}{m-z}.
```

**Theorem 1 (the conjecture fails).**

1. $`F`$ is not quasiconvex in the four examples below.
2. Fix $`T>0`$, the residual parameters $`a,b`$ and any target outage $`0<p<1`$. Then there are finite gains $`C,D,B`$ and shares $`q_L<q_M<q_R`$ with $`F(q_L)<p`$, $`F(q_R)<p`$ and $`F(q_M)>p`$. The three shares can be as close to one, and the three outages as close to $`p`$, as desired.

Part 2 gives no lower bound on the size of the violation.

**Theorem 2 (a safe range).** $`F`$ never increases on $`0\le q\le1`$, and so is quasiconvex, if $`C\le T`$, or if $`C>T`$ and

```math
B\,\frac{C-T}{1+C}\left(1+\frac{C-T}{D}\right)\le T.
```

The case $`C\le T`$ is an immediate corollary of formulas in the paper. These conditions are sufficient, not necessary.

**Added by the referee, checked by two further AI sessions** ([gap-bound.md](gap-bound.md)):

* **A bound on the rise.** If $`C\le T`$ there is no violation. If $`C>T`$, let $`q_*`$ be the share with $`s=T`$ (if there is none, there is again no violation). For $`q_L<q_M<q_R`$ and $`q_0=\max(q_L,q_*)`$,

  ```math
  F(q_M)-\max(F(q_L),F(q_R))\le\frac12\left(\frac{T}{Dq_0}\right)^2.
  ```

* **A test in one variable.** Let $`b>0`$ and $`B(C-T)/(1+C)<T`$. Then $`F`$ is quasiconvex exactly when it never increases, and this holds exactly when one explicit inequality in $`q`$ is true at every share.

## How large is the effect?

All examples have $`a=b=1`$. The last column is the certified lower bound for the rise above both outer values.

| Example | $`C,\ D,\ B,\ T`$ | Shares | Outage | Rise |
|---|---|---|---|---|
| equal gains | $`10^4,\ 1,\ 1,\ 2`$ | 0.2, 0.5, 0.95 | 0.8912, 0.9086, 0.8714 | $`1.73\times10^{-2}`$ |
| unequal gains | $`100,\ 1,\ 2,\ 5`$ | 0.3, 0.7, 0.9 | 0.9924, 0.9969, 0.9951 | $`1.80\times10^{-3}`$ |
| low outage A | $`1000,\ 100,\ 1.00199,\ 1`$ | 0.95, 0.99, 0.999 | all about 0.00995 | $`7.8\times10^{-11}`$ |
| low outage B | $`10^4,\ 100,\ \frac{19991999}{19998000},\ 1`$ | 0.898, 0.948, 0.99999 | all about 0.00995 | $`9.7\times10^{-8}`$ |

**No example shows a practical loss.** In the first two the outage is above 87% and above 99%, so the link is unusable. In example A the rise is only about 8 parts in a billion of the outage itself. Example B, also suggested by the referee, does better, but its rise is still only about 1 part in 100,000 of the outage. Neither could be measured or would matter in a design.

The referee's bound explains why the effect is small when outage is low. With all power at the transmitter, outage is about $`T/D`$ if that is small. If $`q_0\ge\frac12`$, the rise is at most $`2(T/D)^2`$. For $`T/D=0.01`$ that is 0.0002. The largest rise that the referee's numerical search found at the 1% level was much smaller still, about $`1.3\times10^{-7}`$.

## What Lean and the exact arithmetic check

* **Exact arithmetic.** `check.py` encloses the twelve outage values of the table between rational numbers, starting from the closed formula.
* **Lean 4 with Mathlib** evaluates the outage integral for positive unequal coefficients and encloses the nine values of the first three examples, with different estimates from those in `check.py`. For the two high-outage examples it proves that no function that agrees with the integral is quasiconvex on $`[0,1]`$. For example A it proves the inequality between the three values and that the middle one is below 1%.
* **On paper only:** the step from the fading model to the integral, Theorem 1 part 2, Theorem 2, and the referee's two results. For the unequal-gains example Lean also checks that the SINR condition is the same as $`mX+zY\ge T`$.

The Lean part on the main example was added after the referee's report. See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The model, the outage formula and the conjecture** are due to Wang, Dong, Xu and Tao.
* **The two-antenna case was known.** If the first link becomes perfect and $`D=B`$, the problem turns into sharing power between two antennas with one receiving antenna. There, equal sharing is a strict local maximum of the outage for $`T>\frac32`$. See Jorswieck and Boche, [*Outage probability in multiple antenna systems*](https://doi.org/10.1002/ett.1135) (2007), §3.1, equation (23), and Abbe, Huang and Telatar, [*Proof of the outage probability conjecture for MISO channels*](https://arxiv.org/abs/1103.5478) (2011), p. 5. The main example is this known effect, carried over to a relay with a finite gain. We found no earlier text that applies it to this conjecture.
* **What we add** is the certified counterexamples for the relay model, the failure at every target outage, and the second condition of Theorem 2. The bound and the one-variable test are the AI referee's.

We found no earlier answer to the conjecture. The search had gaps, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* The conjecture as printed after (18) states no restriction on gains, noise, residual parameters or rate. The paper's simulations in §IV use a particular normalization. **Nobody checked whether our parameter values lie inside the range that the paper plots.** We do not claim that any plotted curve violates quasiconvexity.
* We do not claim that any bisection run gave a wrong result.
* Everything here is about the approximate SINR objective in (12)–(18). We make no statement about the exact finite-block expression (9), from which the paper derives it.
* Neither referee could open the paper. Both relied on our reading of it.
* **Open question:** into how many separate intervals can the set of shares with outage below a given level fall? The examples show at least two. We have no upper bound.

## Running the checks

From this folder, run `bash verify.sh`. The Python programs need only the standard library. The Lean step needs a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1. If Lean or Mathlib is missing, the script says so and stops with an error after the Python checks.

| Command | What it checks |
|---|---|
| `python3 check.py` | The four examples, in exact fractions. |
| `python3 mutation_test.py` | That 24 shifted bounds and 8 altered inputs are rejected. |
| `bash lean/check.sh` | Compiles `lean/Relay.lean` and checks that only `propext`, `Classical.choice` and `Quot.sound` are used. |
| `bash verify.sh` | All of the above. |
| `bash verify.sh PYTHON` | Also runs the referee's five programs, in about one to two minutes. `PYTHON` is a Python command or absolute path with `numpy`, `scipy` and `mpmath`. |
