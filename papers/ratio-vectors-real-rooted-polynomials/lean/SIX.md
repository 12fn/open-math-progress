# A counterexample for N = 6 in Lean 4

[RatioSix.lean](RatioSix.lean) proves, in Lean 4 with Mathlib, that six simple zeros are not determined by the ratio vector. So Conjecture 2.2 of Horwitz (2008), as printed, is false for N = 6 and exponents 1. This is Theorem 2 of the paper. The proof follows Section 3 of the paper.

## What the theorems say

In Lean the indices start at 0. `Fin 6` stands for six zeros. `p` and `IsRatioVector` are the definitions of `RatioFive.lean`, word for word. They stand in their own namespace `RatioSix`, so both files can be used side by side.

```lean
theorem ratio_vector_six : ∃ (r r' : Fin 6 → ℝ) (σ : Fin 5 → ℝ),
    StrictMono r ∧ StrictMono r' ∧ r 0 = -1 ∧ r' 0 = -1 ∧ r 1 = 0 ∧ r' 1 = 0 ∧ r ≠ r' ∧
    σ = ![1 / 3, 20 / 39, 1 / 2, 19 / 39, 2 / 3] ∧
    IsRatioVector (fun _ => 1) r σ ∧ IsRatioVector (fun _ => 1) r' σ
```

- `exists_pair` also says where the pair comes from: the zeros are `zeros u` and `zeros u'`, where u in (45,46) and u' in (71,72) are zeros of `f`, the quartic of the paper.
- `zeros_isRatioVector`: every positive zero u of `f` gives six zeros with this ratio vector. `zeros_gaps` gives the gaps 1, 13/u, (u² + 73)/(9u), 13/u, 1.
- `not_conjecture_2_2_six` is the negation of the statement of `RatioFive.conjecture_2_2_five` with six zeros instead of five.
- `ratio_vector_six_not_affine`: there is a pair with the same ratio vector that is not related by any x ↦ ax + b.
- `ratio_vector_six_polynomial` is the form for polynomials in `ℝ[X]`: two different products ∏(X − r_k), whose derivatives are zero at the five points that divide the gaps in the ratios 1/3, 20/39, 1/2, 19/39, 2/3.

## What is not covered

- **Theorem 3 of the paper.** It says that the conjecture is false for every N ≥ 6 and all exponents, with ⌊N/3⌋ functions that share a ratio vector. It is proved by hand in Section 4 of the paper and is not in Lean. Only N = 6 with all exponents 1 is treated here.
- **The number of solutions.** The file gives two vectors of zeros. It does not say that there are no others.
- **"The" ratio vector.** That each function has exactly one ratio vector is `existsUnique_ratioVector` in `RatioFive.lean`. It is not repeated here.

## Check it

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
lean/check.sh                # both files, about 15 seconds, should end with LEAN CHECK PASSED
```

`lean` is taken from [elan](https://github.com/leanprover/elan), also from its default folder. The script builds nothing in the project. It compares everything that Lean prints with [axioms-six.txt](axioms-six.txt). So it fails for an error, for a warning, and for any axiom besides the three standard ones. The expected output is:

```
'RatioSix.zeros_isRatioVector' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatioSix.exists_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatioSix.ratio_vector_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatioSix.not_conjecture_2_2_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatioSix.ratio_vector_six_not_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RatioSix.ratio_vector_six_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
```
