# Formalization map

The namespace is `OrdinalSched`. Run [the check script](check.sh) from the project root as described in [README.md](../README.md). It reads [Basic](../base/lean/Basic.lean), [Prices](../base/lean/Prices.lean) and [Jobs](../base/lean/Jobs.lean) from the special case, recompiling them here. No special-case value, solver, external decision or certificate is imported.

## Model

* A word has type `ℕ → Fin m`. Both ranks and machines start at zero. The Python interface numbers machines starting at one. `work a n p i` sums sizes at ranks below n labeled i, and `competitive a r` is the [common definition](../base/lean/Jobs.lean) for all finite inputs. For every nonnegative decreasing prefix, every comparison assignment and any positive capacity M that accommodates its loads, each load of a is bounded by rM. For a nonzero list we can take M to be the minimum over finitely many assignments. Every comparison assignment of a prefix extends to an infinite word for m positive. The empty and all-zero cases impose no additional constraint.
* `horizon a H r` in [Fill](Fill.lean) runs the tests at length H with unit capacity, quantifying over globally nonnegative antitone sequences. Every finite input through H extends to such a sequence by padding zeros, and only the first H entries are used. Likewise only the first H labels matter. Scaling gives exactly the finite ratio of the paper. `attained` in [Ratio](Ratio.lean) uses the finite type of possible first H letters.
* `finiteRatio` and `ratio` are real infima of achievable factors. `repeats u K N` means u at rank K + N + j equals u at rank K + j for every j. A shorter fundamental period is allowed. The extension quantifiers choose u before the inputs. Theorems with K + N use N = H − K.

## Theorems

| File | Role |
|---|---|
| [Fill](Fill.lean) | `test_pack` proves the threshold test fits, by induction on its length. |
| [Tail](Tail.lean) | `capped` uses integer covering caps, `block` repeats a denominator-length prefix, `quota_work` proves the tail inequality by removing the bottom layer. |
| [Extend](Extend.lean) | `fluid` charges fractions of unused space against one bound per machine. `residual` derives these bounds from a finite word, `install` gives a competitive word with that prefix and a repeating tail. `normalized` uses the job equivalence to handle arbitrary lengths and scales. |
| [Ratio](Ratio.lean) | `improve` uses uniform jobs of size m/(H+m−1), also packable by the threshold lemma. `extend` preserves the chosen prefix. `strong_bound` gives the minimum in (2), and `target` states the requested inequality directly. |
| [Effective](Effective.lean) | `effective` verifies explicit ceilings, the horizon bound, a bracket of width at most ε and an extending witness. |
| [Fluid](Fluid.lean) | `fluidRatio` uses the infimum over real shares. `fluid_bound` verifies both sides of the alternate interval. `grid_plan` rounds arbitrary feasible shares and `short_word` bounds both prefix and period. The latter uses the strict slack in m/(K+1) to allow near-minimizers. |
| [Attain](Attain.lean) | `optimum` proves the least-element statement. It diagonalizes over increasingly accurate periodic words, an equivalent route to Section 5. No effective choice of the exact word follows. |

The formal results use existence proofs including classical choice. The explicit greedy tie rule, finite rational algorithms, rational attainment in the share optimization and Python implementation are justified separately in [proof.md](../proof.md). The Lean files do not verify Python execution. The eight printed axiom reports are for `extend`, `strong_bound`, `target`, `effective`, `fluid_bound`, `grid_plan`, `short_word` and `optimum`.
