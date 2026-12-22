# Formalization boundary

`Sampling.lean` uses Lean 4.33.1 with Mathlib. It treats the [five-state example](../five-state.md) only. Run `bash verify.sh` in the main folder for all checks, or `bash lean/check.sh` for Lean alone. `FC` defaults to `$HOME/lean/formal-conjectures`. The script reads its toolchain and compiled package libraries without modifying the checkout. No Python result or generated table enters Lean.

## Dictionary to [equation (7), p. 7](https://arxiv.org/pdf/2201.02787v2#page=7)

| Formal object | Paper meaning |
|---|---|
| `C.start, C.lo, C.hi, C.bad, C.good` | Labels 0 through 4 in the original example. `p` gives their success probabilities. |
| `base f c` and `row c f` | Noiseless expectation and the actual conditional expectation. Weight 495/500 goes to the noiseless expectation and 1/500 goes separately to each label. |
| `law k c f` | $`P^k f(c)`$. The auxiliary zero case is evaluation at $`c`$. The successor composes with one transition on the right. |
| `Val` | Real functions of $`E,t,\tau,C_{\rm prev},H`$ in that order. `age t` is $`T=t+1`$ to make age positive. The lag is unshifted. `false` means dry $`H_2`$, `true` means harvesting $`H_1`$. |
| `next v e t k c h` | Discounted continuation after expenditure, where `e` is the residual energy. Add the current Boolean arrival, cap at 3, then use the two next harvesting states with weights 99/200 and 1/200. |
| `waitCost, skipCost, sendCost` | Cost alternatives of (7). The expense is 0, 1 or 2. Waiting increments lag. Both probe outcomes reset it to 1. Success uses age index 0 and failure uses `t+1`. |
| `probeCost, eq7` | Expectation of the intermediate minimum, then primary minimum when $`E\ge2`$. Below 2 only waiting enters. |
| `fromZero n` | $`n`$ iterations of (7) with terminal cost zero. |
| `noSend, dual` | Never-send cost $`2T+2`$, and subtraction from that cost. |
| `wait, skip, send, post, probe, step` | Savings recursion. `wait` and `skip` are just continuations, so the cost definitions reuse these with the immediate cost added. `conjugate` proves the transformation. |
| `bound, supersolution` | Expected channel cap and its invariance under the savings recursion. `small, poor, rich` are $`D_0,D_{1/125},D_1`$ respectively. |
| `finite n, optimal` | Savings iteration from zero (never send after the horizon), and its pointwise supremum. `sandwich` and `bellman` establish bounds and the fixed point. |
| `upper n, link, compare_iter` | Savings iteration starting from the never-send cost, hence dual to zero-terminal cost iteration. The distance between the two savings iterations is bounded by $`(3/4)^n(2T+2)`$. This follows from the worst one-step growth of the weight with discount. |
| `J, satisfies, cost_limit` | The dual of `optimal` satisfies equation (7) and is the pointwise limit from zero terminal cost. |
| `cost_reversal` | All three strict inequalities for `J` in cost units at the original state. The arguments `3 1 1 start false` denote $`E=3,T=2,\tau=1,C_{\rm prev}=0,H=H_2`$. |
| `mass, works, reversal` | Observation probability and threshold optimality on the support at this state. `reversal` proves strict probing, ordered probabilities with positive mass, strict opposite choices and impossibility of any real threshold. |

The code extends the recursion to natural arguments outside the physical domain for convenience. The initial energy is saturated at 3 and the legal states with $`E\le3`$, $`1\le\tau\le T`$ are closed under all allowed transitions. Unavailable probe actions are never selected by the recursion. The intermediate state uses the energy **before** charging the probe, as in (7).

The formal result concerns the discounted Bellman recursion, including convergence. The identification with an infimum over stochastic history-dependent policies, attainment and the argument about positive-probability histories are proved on paper in [five-state.md](../five-state.md). The ten-slot certificate and ordered variants are separate checks. The three-state and two-state examples, the condition in [stability.md](../stability.md) and the results in [proof.md](../proof.md) are not in Lean. No large finite search is used in Lean. The proof uses real inequalities, induction, finite cases and limits. The last four commands print the axiom dependencies of the main results.
