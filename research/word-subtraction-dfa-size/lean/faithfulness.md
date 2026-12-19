# Mapping the Lean theorem to Problem 2.1

Read [Result.lean](Result.lean) for the two principal theorem
statements. All local declarations are in namespace `Subtraction`.
The source is Inoue and Inazu, [arXiv:2611.09157v2](https://arxiv.org/pdf/2611.09157v2),
version of November 27, 2026.

| Source notion | Lean representation and justification |
|---|---|
| Finite nonempty alphabet, §1.2 | Choose a type `α` with decidable equality and a letter `a : α`. There is no need to use the size of the alphabet in the proof. In particular one can take any nonempty finite alphabet with classical decidable equality, or concretely `Unit` or `Bool`. |
| Word and concatenation | `List α`, with `[]` for the empty word, list append for concatenation and `List.length` for length. `List.replicate i a` denotes the word of i copies. |
| Subtraction set, Def. 1.5 | `Finset (List α)` counts each move once. `exactSize` proves nonemptiness and exclusion of `[]` for each positive parameter. |
| Legal move and Proposition 1.2 | [Words.lean](Words.lean) defines `losing S w` by well-founded recursion on length. For every decomposition `u ++ s = w` with `s ∈ S` and strictly shorter `u`, the prefix must fail to be losing. Strict decrease is automatic on these sets. With no legal suffix this condition is vacuous. The theorem `win_iff` explicitly removes the length guard and gives the existential winning condition when `[] ∉ S`. |
| Winning language | `wins S` is the language of words failing `losing S`. There is no extra boundary condition. `unaryPlay` proves the recurrence on repeated copies of a, using right cancellation to account for every suffix. |
| DFA, Def. 2.1 | Mathlib `DFA α Q` with `[Fintype Q]` has total step, start state and accepting set. `M.accepts` uses the left-to-right fold. Language equality is required on **all** words. The number of states is `Fintype.card Q`. The explicit automaton uses `Fin` of the asserted number, whose cardinal is that number. Any finite state set can be relabeled by a finite type in this universe. |
| Problem 2.1 sizes | `maxLen` uses the natural-number supremum of the finite set of lengths, equal to the maximum here. `totalLen` sums the lengths over the finset. [Sizes.lean](Sizes.lean) checks distinctness via residues and proves both exact formulas. |
| Polynomial independent of S | `counterexamples a p q` takes arbitrary fixed real polynomials, even allowing a different one for each measure. `∀ᶠ n in atTop` means for all sufficiently large natural n. Every recognizing finite DFA then exceeds both evaluations. `polynomialGrowth` uses monomial induction and exponential domination. |
| Achievability and optimality | `exactSize a hn` has both an existential recognizer and a universal lower bound, as well as the exact cardinality and both size parameters. The witness for any n is `family a n`. |

## Proof structure

* [Layout.lean](Layout.lean) contains the literal list of short
  lengths and the three lag types. For each edge, `cost` maps the lag
  to a subtraction. `wireCost` proves positivity and the exact offset
  equation, guarding against truncated natural subtraction. The
  layout checks use `decide +kernel`. Only separation and coverage
  properties of the list are needed. The Python checker additionally
  compares the list with the whole difference-set complement.
* [Game.lean](Game.lean) proves `support` by strong induction and
  `gate` for every block. In `Play n P`, the predicate `P` means
  **losing**. The pulse labeled P in the paper proof is `cell P 88`.
  A missing predecessor gives false via the inequality in `past`.
* [Signals.lean](Signals.lean) derives the Boolean equations from the
  actual wires. [Counter.lean](Counter.lean) proves the pulse,
  conservation of addition, and the first pass through all values.
  `pack` reads least significant bit first. `dfaBound` in Words
  uses only the direct bit tests at offset 132.
* [Period.lean](Period.lean) and [Exact.lean](Exact.lean) prove
  divisibility of every eventual period and repetition beginning at
  heap 41. `exactStart` excludes any earlier start for any positive
  period. [Sharp.lean](Sharp.lean) proves the optimal state count
  via `sharpLower` and `sharpUpper`. The latter uses `reset` to
  handle arbitrary inputs.
* The intermediate results quantified over `Play` are instantiated
  using `unaryPlay`. Neither main theorem assumes an outcome sequence,
  recognizer existence, a period theorem or a certificate as a hypothesis.

The separate Miklós–Post argument and prior-work discussion are written
proofs outside Lean. No result from them is imported. Use
`FC=~/lean/formal-conjectures ./lean/check` from the parent directory.
See [verification.txt](verification.txt) for the build and axiom report.
