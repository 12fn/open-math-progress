# How the Lean statement matches the text

The folder [LorenzFull](LorenzFull) holds the analysis (`Core.lean`), the splitting lemmas (`Split.lean`), ten checked certificates (`CertA.lean` to `CertJ.lean`) and the main theorem (`Main.lean`). It imports only Mathlib.

For $`1<r\le71/2`$, with $`\sigma=10`$ and $`\beta=8/3`$, the theorem `LorenzMean.isGreatest_mean_x2z_full` states:

```lean
IsGreatest {m : EReal | ∃ x y z : ℝ → ℝ, IsLorenzSolution r x y z ∧ m = meanX2Z x z}
  ((8 / 3 * (r - 1) ^ 2 : ℝ) : EReal)
```

| In words | In Lean |
|---|---|
| a trajectory for t ≥ 0 | `IsLorenzSolution r x y z`: the three equations as `HasDerivWithinAt … (Ici 0) t` for every t ≥ 0. This is the ordinary derivative for t > 0 and the right derivative at 0 |
| limsup of the average of x²z over [0, T] | `meanX2Z x z`: `Filter.limsup … atTop` in `EReal`, with Mathlib's interval integral |
| the maximum over all trajectories equals β(r−1)² | `IsGreatest`: the value is attained and is an upper bound |

Points a reader should check:

* The functions are total (`ℝ → ℝ`), but nothing is assumed about them for t < 0, and the mean uses only t ≥ 0.
* `EReal` makes the limsup meaningful without assuming boundedness. Boundedness is proved (`IsLorenzSolution.bounded`), not assumed.
* Mathlib's integral returns 0 for a function that is not integrable. That cannot matter here, because solutions are continuous on [0, ∞).
* The statement concerns solutions that exist for all t ≥ 0. That every initial condition has one is proved by hand in section 0.1 of [proof.md](../proof.md). It is not in Lean, and the theorem does not need it.
* The mean is a limsup. The same bound for a liminf or a limit follows at once.

**Not in Lean:** Remark 1 (σ ≤ 1), Theorem 3 (when the maximum is attained), the degeneracy at the Hopf value, Theorem 4 (failure for r ≥ 35.8645) and Corollary 5 (large r).

## How it works

`Core.lean` defines integer polynomials as lists, with proved soundness lemmas, and a Boolean check `Cert.check`. For the certificates A to D, one theorem `certX_check` is proved by `decide +kernel`. For E to J the same check is split into one such theorem per matrix block, which keeps the memory low. Either way the Lean kernel does the arithmetic. The certificates are those of `checks/cert/`, rewritten in whole numbers. There is no `sorry`, no `native_decide` and no added axiom.

## Running it

`bash run.sh` compiles the 13 files one after the other, prints the time for each, and ends with

```text
'LorenzMean.isGreatest_mean_x2z_full' depends on axioms: [propext, Classical.choice, Quot.sound]
```

It needs Lean 4.33.1 and a project with a built Mathlib. Set `FC` to its folder. On 22 December 2026 it took 14 minutes on one core, 8 of them for `CertB.lean`, with memory limited to 4 GB (`MEM=4G`, which uses systemd). The referee also rebuilt all files from source.
