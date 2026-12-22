# What the Lean statements represent

The reference is [Wang, Dong, Xu and Tao](https://doi.org/10.1109/LCOMM.2015.2411596), pp. 784–785. Equation numbers refer to that letter. All scalars are real. In each example $`P_s=P_r=P_t=N_d=N_r=a=b=1`$, $`q_1=q`$ and $`q_2=1-q`$. To obtain the threshold $`T`$ from (13), take $`L=100`$, $`\tau=1`$ and $`r=100\log_2(1+T)/101`$.

## Unequal gains: C = 100, D = 1, B = 2, T = 5

| Name in `Relay` | Connection to the model |
|---|---|
| `sr` | $`\gamma_{sr}`$ in (12) with squared source–relay gain 100 and $`V=1-q`$ from (4). |
| `sinr` | Equation (12) with $`\gamma_{sd}=qx`$ and $`\gamma_{rd}=2(1-q)y`$. Here $`x,y`$ stand for unit-mean exponential variables. |
| `success_iff` | The equivalence of the two forms of the success condition, for all shares in the closed unit interval, all real $`x`$ and all $`y\ge0`$. The coefficient of $`y`$ is called `weight`. |
| `integralCDF m z` | Equation (14) at threshold 5 for positive coefficients $`m,z`$, after scaling the relay variable to mean one and leaving out the range where the integrand vanishes. |
| `evaluate` | The value of that integral for $`m,z>0`$ and $`m\ne z`$. |
| `cdf`, `branch` | Equation (17), with the case of zero source power and the removable singularity filled in. The three checked points use `branch`. |
| `point3`, `point7`, `point9` | Strict bounds on both sides at the three shares. |
| `counterexample` | `cdf` is not quasiconvex on the closed unit interval, in the sense of Mathlib's `QuasiconvexOn`. |
| `integral_counterexample` | The same for **any** real function that agrees with `integralCDF` at interior shares of positive weight. This does not depend on the other branches, on conventions at the ends, or on our transcription of (17). |

## Equal gains: C = 10000, D = B = 1, T = 2

This part was added after the referee's report.

| Name in `Relay.Equal` | Connection to the model |
|---|---|
| `sr`, `z` | $`s=10^4q/(2-q)`$ and $`z=(1-q)(s-2)/(1+s)`$. |
| `F` | `integralCDF` with coefficients $`\frac52q`$ and $`\frac52z`$. Multiplying both coefficients and the threshold 2 by $`\frac52`$ does not change the event. It describes the outage where $`z>0`$. |
| `bounds1`, `bounds2`, `bounds3` | Outage is between 0.891 and 0.892 at $`q=\frac15`$, between 0.908 and 0.909 at $`q=\frac12`$, and between 0.871 and 0.872 at $`q=\frac{19}{20}`$. |
| `not_quasiconvex` | Any real function that agrees with `F` at interior shares with $`z>0`$ is not quasiconvex on the closed unit interval. |

## Low outage A: C = 1000, D = 100, B = 1.00199, T = 1

| Name in `Relay.Low` | Connection to the model |
|---|---|
| `sr`, `z` | $`s=1000q/(2-q)`$ and $`z=B(1-q)(s-1)/(1+s)`$. |
| `F` | `integralCDF` with coefficients $`500q`$ and $`5z`$. Both coefficients and the threshold are multiplied by 5. The function is used only at the three shares, where $`z>0`$. |
| `bounds1`, `bounds2`, `bounds3` | Strict bounds on both sides at the three shares. |
| `violation` | The middle value is larger than both outer values and is below 1/100. That this contradicts quasiconvexity is an easy step on paper, since 19/20 < 99/100 < 999/1000. |

## What is not in Lean

The formalization starts from the deterministic success condition and the outage integral. It does not build the random fading model, and it does not cover the approximation that leads to (12). Low-outage example B, the theorem for every target outage, the safe range and the results in `gap-bound.md` are proved on paper only. For example B the values are enclosed by `check.py`. For the equal-gains example and example A, the equivalence between the SINR condition and the inequality with $`m`$ and $`z`$ is on paper.

The exponential estimates use Mathlib's `Real.exp_bound` with rational arguments. The script `check.sh` prints the axioms used by the main theorems. They are `propext`, `Classical.choice` and `Quot.sound`.
