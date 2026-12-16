import J21
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

open Real (exp)

theorem exp_factor {u : ℝ} (hu : |u| ≤ 1) :
    exp (u/8-1/32) ≤ 1+u/8 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  have ht : |u/8-1/32| ≤ 5/32 := by rw [abs_le];constructor <;> linarith
  have hs := sq_le_sq.mpr (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5/32)]; exact ht : |u/8-1/32| ≤ |(5:ℝ)/32|)
  have he := Real.abs_exp_sub_one_sub_id_le (ht.trans (by norm_num))
  linarith only [hs,(abs_le.mp he).2]

def score (L : Finset ℕ) (x : ZMod P) : ℝ := ∑ a ∈ L, ((phase a x).re/8-1/32)

theorem score_lower (L : Finset ℕ) (x : ZMod P) :
    exp (score L x) ≤ riesz L x := by
  rw [score,Real.exp_sum,riesz]
  exact prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun _ _ => exp_factor (phase_range ..))

theorem tangent (L : Finset ℕ) (x : ZMod P) (t : ℝ) :
    exp t * (1+score L x-t) ≤ riesz L x := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (score L x-t)) (Real.exp_pos t).le
  rw [← Real.exp_add,add_sub_cancel] at hh
  linarith only [hh,score_lower L x]

def Strong (A : Finset (ZMod P)) (a : ℕ) :=
  (A.card:ℝ)/2 ≤ ∑ x ∈ A, (phase a x).re

theorem score_sum (ht : ∀ a ∈ L, Strong A a) :
    (L.card:ℝ)/32*A.card ≤ ∑ x ∈ A, score L x := by
  have he (a) (ha : a ∈ L) :
      (A.card:ℝ)/32 ≤ ∑ x ∈ A, ((phase a x).re/8-1/32) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← Finset.sum_div]
    have hh := ht a ha
    unfold Strong at hh
    linarith
  unfold score
  rw [sum_comm]
  apply le_trans _ (sum_le_sum he)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end A239428.Cyclic
