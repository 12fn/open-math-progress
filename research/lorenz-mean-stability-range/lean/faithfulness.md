# How the Lean statements match the text

There are two main theorems, `isGreatest_mean_x2z` in [LorenzStable.lean](LorenzStable.lean) (Theorem A) and `isGreatest_mean_x2z_hopf` in [LorenzH.lean](LorenzH.lean) (a part of Theorem B). In the files `sg` is σ and `bt` is β. Both theorems have the conclusion

```lean
IsGreatest {m : EReal | ∃ x y z : ℝ → ℝ, IsLorenzSolution sg bt r x y z ∧ m = meanX2Z x z}
  ((bt * (r - 1) ^ 2 : ℝ) : EReal)
```

| Theorem | Hypotheses on the real numbers `sg`, `bt`, `r` |
|---|---|
| `isGreatest_mean_x2z` | σ > 0, β > 0, σ ≤ β + 1, r > 1 |
| `isGreatest_mean_x2z_hopf` | 3/10 ≤ β, β + 1 < σ ≤ 2(β + 1), 1 < r ≤ σ(σ+β+3)/(σ−β−1) |

The theorem `mean_x2z_le` is the bound alone, for one solution, under the hypotheses of the first line.

| In words | In Lean |
|---|---|
| a trajectory for t ≥ 0 | `IsLorenzSolution sg bt r x y z`: the three equations as `HasDerivWithinAt … (Ici 0) t` for every t ≥ 0. This is the ordinary derivative for t > 0 and the right derivative at 0 |
| limsup of the average of x²z over [0, T] | `meanX2Z x z`: `Filter.limsup … atTop` in `EReal`, over real T, with Mathlib's interval integral |
| the maximum over all trajectories equals β(r−1)² | `IsGreatest`: the value is attained and is an upper bound |

Points a reader should check:

* The functions are total (`ℝ → ℝ`), but nothing is assumed about them for t < 0, and the mean uses only t ≥ 0.
* `EReal` makes the limsup meaningful without assuming boundedness. Boundedness is proved, not assumed.
* Mathlib's integral returns 0 for a function that is not integrable. That cannot matter here, because solutions are continuous on [0, ∞).
* Attainment is shown only by the constant solution at $`C_+`$.
* The number $`r_H`$ appears only as a formula. Lean does not say that stability is lost there.

**Not in Lean:** that a solution exists for every starting point (by hand, Section 0 of [proof.md](../proof.md); the theorems do not need it); which trajectories attain the maximum in Theorem A; linear stability; the short proof and the convergence statement (Sections 1.5 and 1.6); the restatement with $`\varphi`$ (Section 2); and all of Theorem B outside β ≥ 3/10, σ ≤ 2(β+1).

## How it works

`LorenzStable.lean` stands alone. It uses identity (3) of [proof.md](../proof.md), with two choices of the constant $`c`$, one for $`\theta\ge0`$ and one for $`\theta<0`$. They are not the constant of (A5), but serve the same purpose. `checks/check_theorem_a.py` checks them too.

The part for Theorem B uses simpler constants than the table in Section 3.3: $`R=0`$, $`a=1`$, $`c=1/2`$. The files `LorenzL`, `LorenzQ`, `LorenzP0` and `Lorenz_f*` contain the polynomial identities and signs, `LorenzR` puts the constants together, and `LorenzH` proves the theorem. The files `Sp_*` hold algebraic steps of `LorenzR` as separate lemmas. The second referee made this division, because the undivided file needs more than 3 GB of memory. The statement in `LorenzR` was not changed.

There is no `sorry`, no `native_decide` and no added axiom.

## Running it

`bash run.sh` compiles the 19 files one after the other and prints the time for each. It then checks that Lean reported exactly this for both theorems, and stops with an error otherwise:

```text
'LorenzMean.isGreatest_mean_x2z' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMean.isGreatest_mean_x2z_hopf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`bash run.sh A` compiles only Theorem A, in less than a minute. The script needs Lean 4.33.1 and a project with a built Mathlib. Set `FC` to its folder. On 22 December 2026 all files took about five minutes on one core, with memory limited to 3 GB (`MEM=3G`, which uses systemd).
