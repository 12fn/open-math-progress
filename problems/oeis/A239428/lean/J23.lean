import J22
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

open Real (exp)

theorem Spaced.exponential (hl : Spaced L) (hp : ∀ a ∈ L, 2*a ≤ P)
    (hs : ∀ a ∈ L, Strong A a) :
    exp ((L.card:ℝ)/32)*A.card ≤ (P:ℝ) := by
  let t := (L.card:ℝ)/32
  have h : (∑ x ∈ A, riesz L x) ≤ (P:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => riesz_nonneg ..)).trans_eq
      (hl.sum hp)
  have hh := sum_le_sum (s:=A) (fun x _ => tangent L x t)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  apply le_trans _ (hh.trans h)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold t
  linarith only [score_sum hs]

theorem Spaced.size (hl : Spaced L) (hp : ∀ a ∈ L, 2*a ≤ P)
    (hs : ∀ a ∈ L, Strong A a) (hd : P ≤ 2^d*A.card) :
    L.card ≤ 32*d := by
  have ha : 0 < A.card := Nat.pos_of_mul_pos_left ((NeZero.pos _).trans_le hd)
  have hq : (P:ℝ) ≤ 2^d*(A.card:ℝ) := by exact_mod_cast hd
  have ht : exp ((L.card:ℝ)/32) ≤ (2:ℝ)^d :=
    le_of_mul_le_mul_right ((hl.exponential hp hs).trans hq) (by positivity : 0 < (A.card:ℝ))
  have hh : (2:ℝ)^d ≤ exp d := by
    rw [← mul_one (d:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) d
  have he := Real.exp_le_exp.mp (ht.trans hh)
  exact_mod_cast (show (L.card:ℝ) ≤ 32*d by linarith)

end
end A239428.Cyclic
