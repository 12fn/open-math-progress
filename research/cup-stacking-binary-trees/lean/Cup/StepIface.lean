/-
Interface between the game-theoretic part (Lemma M, file Mix.lean) and the purely arithmetical part of the
Step Theorem (proof.md, Theorem 7.2, Steps 1-4 and 6).  Nothing is proved here: `StepArith` is a `Prop`,
proved in `StepArith.lean` and used in `StepThm.lean`.
-/
import Mathlib

namespace Cup

/-- The shift `d` for the residue `r = h mod 4` (proof.md, Section 7, table). -/
def stepD : ℕ → ℕ
  | 0 => 4 | 1 => 1 | 2 => 2 | _ => 3

/-- The number of classes `m` for the residue `r = h mod 4`. -/
def stepM : ℕ → ℕ
  | 0 => 6 | 1 => 4 | 2 => 4 | _ => 6

/-- An edge `(c, i, c', j)` of the pair graph: objects of class `c` and kind `i` (movers) jump onto objects of
class `c'` and kind `j` (receivers). -/
structure PEdge where
  c : ℕ
  i : ℕ
  c' : ℕ
  j : ℕ
  deriving DecidableEq, Repr

/-- The edge set `E = {(c, i, c', j) : c, c' < m, i = c + c' - d, 0 ≤ i ≤ 3, 0 ≤ j ≤ 3, j ≡ c (mod 2)}`, in the
order used by `checker.py` and by the rows of the matrices `R` of `asym.json`. -/
def pairEdges (r : ℕ) : List PEdge :=
  (List.range (stepM r)).flatMap fun c => (List.range (stepM r)).flatMap fun c' =>
    (List.range 4).filterMap fun j =>
      if stepD r ≤ c + c' ∧ c + c' ≤ stepD r + 3 ∧ j % 2 = c % 2 then some ⟨c, c + c' - stepD r, c', j⟩ else none

/-- Kind distribution within `eps = 1/5000` of uniform: `|n_k / |n| - 1/4| ≤ 1/5000` for `k = 0..3`,
written without division. -/
def KindGood (n : ℕ → ℕ) : Prop :=
  ∀ k < 4, 5000 * |4 * (n k : ℤ) - ∑ k' ∈ Finset.range 4, (n k' : ℤ)| ≤ 4 * ∑ k' ∈ Finset.range 4, (n k' : ℤ)

/-- The arithmetical content of the Step Theorem.  Given, for each class `c < m`, a near-uniform vector
`Nc c` of object counts of weight `v0 + c` with the common cup count `Mass`, there are mixing weights `t`
(summing to `2^20`) and an integer pairing `x` on the edges of the pair graph that uses every object exactly
once (`A x = Y`) and whose receiver-kind totals `F` are again near-uniform. -/
def StepArith : Prop :=
  ∀ (r v0 Mass : ℕ) (Nc : ℕ → ℕ → ℕ), r < 4 → 1002 ≤ v0 → Even v0 → 0 < Mass →
    (∀ c < stepM r, ∑ k ∈ Finset.range 4, Nc c k * (v0 + c - k) = Mass) →
    (∀ c < stepM r, KindGood (Nc c)) →
    ∃ (t : ℕ → ℕ) (x : PEdge → ℕ),
      (∑ c ∈ Finset.range (stepM r), t c = 2 ^ 20) ∧ (∀ c < stepM r, 1 ≤ t c) ∧
      (∀ c < stepM r, ∀ k < 4,
        (((pairEdges r).filter fun e => e.c = c ∧ e.i = k).map x).sum +
          (((pairEdges r).filter fun e => e.c' = c ∧ e.j = k).map x).sum = t c * Nc c k) ∧
      KindGood (fun j => (((pairEdges r).filter fun e => e.j = j).map x).sum)

end Cup
