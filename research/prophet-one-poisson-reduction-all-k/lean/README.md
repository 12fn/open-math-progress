# What the Lean check proves

From the parent directory use Lean 4.33.1 and the existing Mathlib build.

```sh
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G ./lean/check.sh
```

[Diagonal.lean](Diagonal.lean) verifies the finite comparison and deletion argument for every positive $K=k-1$, under specified analytic hypotheses. The seven printed theorems use only propext, Classical.choice and Quot.sound. No sorry or native_decide is used.

## Interpretation

* `Prefix` constructs the pair of arrays $c,w$ from [§5](../proof.md). Start with unit mass at $K$. Trial convolution uses the reversed index $i=K-S$. Counts above $K$ can be ignored forever. Tests at $b=k-j$ keep $w_i$ only for $`i<b`$, leaving $c$ unchanged. The entry $w_0$ may be retained because it can never return to a positive state or contribute any reward.
* `prefix_valid` proves log-concavity in the product form `Balanced`, nonnegativity, support and $w_i=s_i c_i$ with nonincreasing nonnegative $s$. It proves the product inequalities directly by Bernoulli convolution. This avoids any need to formalize an interval-support criterion separately.
* `Race Q` takes $Q(t,l,i)=Q_t(i,l-i)$ in §4. It requires zero at $i=0$, nonnegativity on the diagonal, and the one-step comparison implication for the sum of child probabilities. The implication follows by conditioning up to the earlier deadline as in §4, because the larger index wins on no arrivals and the two jump types have equal density. A separate hypothesis sets the entry at $i=l+1$ to zero. Lean proves the induction including the reflected case in `comparison`.
* `diagonal` proves (10) via finite upper level sets, with $x=i-1$. `regroup` checks the change of summation indices, and `sign` proves (9) including the endpoint with second allowance $-1$. The function `A K Q t c x` is $A_x$ and `E K Q t c x` is $E_{x+1}$ at $t=0$. The indexing difference keeps both sums on diagonal $x+r$.
* `derivative` proves the sign of the differentiated expression using (3) and the right side of (6). `mix_antitone` uses the product rule, finite summation and the mean value theorem. `trial_cut` also checks the index shift from the mixture to the new prefix, and `test_cut` handles deleting a stopping test.
* `History` tracks the accumulated expectation $R$ from stops at positive states. Set $\mathrm{payoff}(c,i)=Ci-\sum_{r=0}^K(r+1)c_r$, since $k-S=i+1$ at residual $i$. Take $U(c,i)=U_i(0)$ in (2) with the unconditional residual masses $c$ and any omitted probability at counts $\ge k$. The values of $U$ away from valid arrays can be filled arbitrarily. The derivative hypotheses concern interior trial probabilities only. `cut_bound` and `final_bound` prove the upper comparison (11) from these inputs, for arbitrary histories ending with zero live mass on positive states.

## Analytic hypotheses outside Lean

`Continuation` assumes $U_0=0$, the obstacle bound $U_i\ge\mathrm{payoff}(c,i)$ for positive states, continuity on the closed trial-probability interval, and the sensitivity conditions of §§2–4. Concretely, at each interior trial probability there must be a single race array satisfying the one-step conditions above such that the parameter derivative is $A_i$ and $(1-p)A_{x+1}+pE_{x+1}\le U_{x+1}-U_x$. These follow in the paper proof from (2)–(6) and conditioning on the independent count. The race representation and these analytic inputs are mathematical proofs outside the kernel. The original reduction, interpretation of the arrays, Poisson realization, equality cases, interval checker and ordered relaxation analysis are also outside this Lean check.
