# The Lean proof

[TraceRatio.lean](TraceRatio.lean) proves in Lean 4 with Mathlib both theorems of the [page](../README.md), and the example that some condition is needed. The definitions and statements are at the top of the file, the proofs follow.

Source of the conjecture: G. Ferrandi, I. V. Kravchenko, M. E. Hochstenbach, M. R. Oliveira, *On the trace ratio method and Fisher's discriminant analysis for robust multigroup classification*, arXiv 2211.08120, Conjecture 8. The statement was compared with version 2 of the paper on arXiv.

## What is proved

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
Notation: B is symmetric positive semidefinite, W is symmetric positive definite, k ≥ 1. V_k is any n × k matrix with orthonormal columns that maximises tr(VᵀBV)/tr(VᵀWV) (`IsMaximiser`).

| Theorem | Statement |
|---|---|
| `conjecture8` | If the best spaces for k and k+1 are unique, then tr(V_kᵀBV_k) ≤ tr(V_{k+1}ᵀBV_{k+1}). |
| `strongForm` | Uniqueness is assumed only for k, and only if the two best ratios are equal. Also tr(V_kᵀWV_k) < tr(V_{k+1}ᵀWV_{k+1}). The numerator grows strictly if B is positive definite. |
| `chainDown` | No uniqueness: below every maximiser for k+1 there is one for k with both inequalities. |
| `chainUp` | No uniqueness: above every maximiser for k < n there is one for k+1 with both inequalities. |
| `uniquenessNeeded` | There are positive definite 3 × 3 matrices B, W with maximisers for k = 1 and k = 2 in the wrong order. (The proof uses B = 2W, W = diag(10, 1, 1).) |
| `ratio_antitone` | The best ratio does not increase with k. |
| `exists_isMaximiser` | Maximisers exist for 1 ≤ k ≤ n. |

`UniqueSubspace B W k` says that all maximisers for k have the same column space. Mathlib's `PosSemidef` and `PosDef` include that the matrix is symmetric.

## Differences from the source

* The formal version of DeepMind was not available, only its description. The Lean statements were not compared.
* The uniqueness condition in `Conjecture8` is taken from that description. The paper discusses uniqueness, but its conjecture does not state such a condition.
* W is assumed to be positive definite. This is the assumption of the conjecture. The case of a singular W is not in the file.

## Differences from the proof on the page

* Step 1: the page leaves out one column with m_j ≤ 0. The file takes the average over all columns (`exists_drop`).
* Steps 2 to 5 are the lemmas `exchange` and `core`.

## What is not proved

* The three remarks of the page, and nothing about whether the result is new.

## How to check it

The file was compiled with Lean 4.33.1 and Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`):

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
./check.sh                   # a few seconds, should end with LEAN CHECK PASSED
```

The Lean proof was written by a Claude model (Anthropic). Another session compiled it again and compared the statements with the page.
