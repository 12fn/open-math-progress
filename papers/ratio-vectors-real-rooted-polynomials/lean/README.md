# The case N = 5 in Lean 4

The counterexample for N = 6 is in a second file, see [SIX.md](SIX.md).

[RatioFive.lean](RatioFive.lean) proves, in Lean 4 with Mathlib, that five zeros are determined by the ratio vector and the exponents, up to $`x\mapsto ax+b`$ with $`a>0`$. This is Theorem 1 of the paper for N = 5. The proof is the one in the paper.

## What the theorems say

In Lean the indices start at 0. `Fin 5` stands for five zeros.

- `p m r x` is $`\prod_k|x-r_k|^{m_k}`$ with real exponents.
- `IsRatioVector m r σ` says: for every gap j the number $`\sigma_j`$ lies strictly between 0 and 1, and p has derivative 0 at the point $`r_j+\sigma_j(r_{j+1}-r_j)`$.

```lean
theorem ratio_vector_five_affine {m r r' : Fin 5 → ℝ} {σ : Fin 4 → ℝ} (hm : ∀ k, 0 < m k)
    (hr : StrictMono r) (hr' : StrictMono r')
    (h : IsRatioVector m r σ) (h' : IsRatioVector m r' σ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ k, r' k = a * r k + b
```

- `ratio_vector_five` is the same as an "if and only if".
- `conjecture_2_2_five` is the form that is printed in Horwitz's paper: if the first two zeros are −1 and 0 in both cases, then all zeros agree.
- `existsUnique_ratioVector`, for any number of zeros: there is exactly one ratio vector. So the hypotheses can be met, and "the" ratio vector makes sense.

## What is not covered

- **Absolute values.** Horwitz writes $`(x-r_k)^{m_k}`$ also for real exponents and does not say what this means for a negative base. The Lean file uses absolute values, like the paper. For whole-number exponents the two functions differ at most by a sign in each gap, so the turning points inside the gaps are the same. This remark is not in Lean.
- **Nothing about N = 3 and N = 4.** They are known, and the paper has short proofs.
- **Nothing about N ≥ 6,** where the conjecture is false for all exponents. The explicit pair for N = 6 and exponents 1 is in [RatioSix.lean](RatioSix.lean). Theorem 3 of the paper, for all N ≥ 6 and all exponents, is not checked in Lean.

## Check it

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
lean/check.sh                # about 15 seconds, should end with LEAN CHECK PASSED
```

`lean` is taken from [elan](https://github.com/leanprover/elan), also from its default folder. The script builds nothing in the project. It compares everything that Lean prints with [axioms-five.txt](axioms-five.txt) and [axioms-six.txt](axioms-six.txt). So it fails for an error, for a warning, and for any axiom besides the three standard ones `propext`, `Classical.choice` and `Quot.sound`.
