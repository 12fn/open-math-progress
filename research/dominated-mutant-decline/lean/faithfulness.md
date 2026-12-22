# What the Lean theorems express

The file uses Lean 4.33.1 and the compiled Mathlib dependencies of formal-conjectures. Run `bash lean/run.sh` from the package root. Both theorems print their transitive axiom dependencies. All products and sums are over natural-number ranges, with values in the reals. No finite numerical bound on the population or discretization of payoffs enters either theorem.

## Dictionary

In [Pires and Broom, §2](https://arxiv.org/pdf/2207.07716#page=3), let the number of A players in a transient state be $`i+1`$, and $`m=N-1`$. Lean names below are in namespace `Moran`.

| Paper or proof | Lean | Meaning |
|---|---|---|
| Table 1 | `a b c d : ℝ` | Raw payoffs in row order. Positivity of $`c,d`$ follows from that of $`a,b`$ and the two weak inequalities. |
| (1)–(4) | `fit u v w m k` | Fitness when exactly $`k`$ of the $`m`$ opponents play A. The two calls use $`i`$ for A and $`i+1`$ for B. |
| (5)–(7) | `up`, `down`, `Harmonic` | Counts $`u=i+1`$, $`v=N-i-1`$. Birth is fitness-proportional and death is uniform among $`u+v`$. The residual probability multiplies the unchanged value. Boundary values are zero and one. |
| (8)–(10) | `rho`, `increment`, `formula` | The $`j=0`$ empty product contributes one. Product indices $`0\le i<j`$ represent paper states $`1,\ldots,j`$. The ratio uses (3)–(4) and specializes to (10) at $`w=1`$. `formula` derives the value at one from the first-step equations. |
| Effective entries | `eff`, `absorb`, `eff_pos`, `eff_le`, `Game` | The game used internally has positive A entries and weak row inequalities. The determinant is computed after the substitution. |
| Telescoping | `Game.factor`, `rho_eq` | Product equals $`T_j/b`$ using effective $`b`$, so the reciprocal is $`S_m/b`$. |
| Grid comparisons | `Game.pleft`, `Game.pright`, `Game.weight`, `Game.stepCmp` | Unshifted and shifted product inequalities, strict weight bound and shifted determinant. |
| Split in §3 of the proof | `Game.base`, `Game.V`, `Game.vsucc`, `Game.vright` | $`U_j,V_j`$, recursion and shifted induction. |
| Main result | `Game.increase`, `decline`, `harmonic_decline` | The first proves $`S_m<S_{m+1}`$. The second compares the explicit probabilities. The third compares the values at one of any two solutions of the respective first-step systems. |

## Scope

The theorem on the product expression is unconditional given the numerical hypotheses. The theorem on first-step systems takes the equations as hypotheses. It does not prove that a solution exists. Existence is elementary (normalized partial sums of the products) but is not formalized. Identifying the actual hitting probabilities as solutions uses conditioning on the first update, as explained in the paper proof. There is no construction of a probability measure on infinite paths in this file. All divisions used in the comparison are justified at the relevant indices. Lean's total definitions outside the intended ranges have no role in the statement.

Verification uses the kernel for symbolic reasoning and finite-sum inductions. The separate Python computations provide optional evidence about other statements and are never imported.
