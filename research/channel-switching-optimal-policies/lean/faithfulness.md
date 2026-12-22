# What the Lean files prove and what they do not

Run `bash lean/check.sh` from the main folder. It needs a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib, found through the variable `FC` (default `~/lean/formal-conjectures`). We used Lean 4.33.1. The axioms used are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`.

## Covered

All variables are real numbers. The paper's $`\gamma`$ is `a`, its cost $`c`$ is `c`, and its gap is $`\tau=-a\log r`$. A channel turns good at rate 1 and bad at rate $`(1-a)/a`$.

* **`Channel.threshold`**: for $`0<a<1`$ and $`0<c<a^2`$ there is exactly one $`r`$ in $`(0,1)`$ with $`\Phi(r)=a^2-c`$, where $`\Phi`$ (`phi`) is the function in §2.2 of the [proof](../proof.md).
* **`Channel.verification`**: for the same $`a`$ and $`c`$ there are such an $`r`$ and two functions $`f,g`$ (the biases $`h_0,h_1`$ for a bad and a good selected channel) that satisfy `System` at every $`p`$ in $`[0,1]`$, with the gain $`a+2(1-a)rk`$ and $`k=a/(2-a+ar^2)`$. Here $`p`$ is the probability that the hidden channel is good. `System` says that $`f`$ and $`g`$ have true derivatives at $`p`$ and that
  * waiting never exceeds the gain (equality for a good selected channel, and for a bad one below the threshold $`q=a(1-r)`$),
  * changing from a bad channel never helps, with equality at and above $`q`$,
  * changing from a good channel loses at least $`c`$. The Lean inequality leaves out the cost, which makes it stronger.
* **Three scalar inequalities**: `full_flow` and `full_jump` are the bounds on waiting and on a change used in §1 (all channels observed). `costly_jump` is the bound on a change used in §2.1 (high cost).

The other lemmas prepare these. `low`, `hi`, `gap`, `upGap` are the formulas for $`h_0`$ and $`h_1-h_0`$ below and above $`q`$, `z` is $`1-p/a`$, `d₀` and `d₁` are the slopes below $`q`$, and `price` is equation (4) of the proof.

The referee's file [restate_tail.lean](../audit-opus/restate_tail.lean) is compiled together with `Channel.lean`. It derives that equation (2) of the paper, in its original form with $`\tau`$, has a positive solution, and it writes `System` out with ordinary derivatives. It does not state that this $`\tau`$ is the only one. That follows on paper, since $`\tau=-a\log r`$ matches the values $`\tau>0`$ with the values $`0<r<1`$.

## Not covered

These parts are proved only on paper:

* the random process, the policies and the average reward,
* the formulas for the probabilities given the observed history,
* the step from the pointwise inequalities to a bound for every policy,
* that the biases are bounded (not a stated conclusion in Lean),
* that the rules attain the value, and that the threshold in $`p`$ is the timer rule,
* the inequality for waiting at high cost, and the consequence for staying,
* everything at $`c=0`$,
* the referee's [extension](../audit-opus/EXTENSION.md).

The Python checks are separate and are not used by Lean.
