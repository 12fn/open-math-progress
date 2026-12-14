import Mathlib
namespace OMA.S_oeis_a284156
def s (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- `m` is 4-untouchable: `m` is in the image of `s_3` but not in the image of `s_4`. -/
def IsUntouchable4 (m : ℕ) : Prop :=
  (∃ n : ℕ, s^[3] n = m) ∧ ¬ ∃ n : ℕ, s^[4] n = m

end OMA.S_oeis_a284156
namespace OMA.R_oeis_a284156_R1

open OMA.S_oeis_a284156
open Filter

/-- The known zero-density theorem for odd numbers outside the fourth iterate image. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ =>
    (Set.ncard {m : ℕ | m ≤ x ∧ Odd m ∧ ¬ ∃ n : ℕ, s^[4] n = m} : ℝ) / (x : ℝ))
    atTop (nhds 0)

/-- Existence of the asymptotic density of the even fourth-layer difference. -/
def H2 : Prop :=
  ∃ d : ℝ, Tendsto (fun x : ℕ =>
    (Set.ncard {m : ℕ | m ≤ x ∧ Even m ∧ IsUntouchable4 m} : ℝ) / (x : ℝ))
    atTop (nhds d)

end OMA.R_oeis_a284156_R1
