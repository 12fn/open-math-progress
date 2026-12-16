import BaI
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

def pay (Q : ℕ) := 896*(Q*Q)+288*Q
def shared (Q K : ℕ) := 64*Q*K-pay Q

theorem first_cost (f : Fin K ↪ Rows Q) :
    6*K-116*Q ≤ ∑ i, group (f i).1 := by
  have a := Sharp.floor_sum f (fun x => group x.1) 6
  have h : (∑ x : Rows Q, (6-group x.1)) = Q*116 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      ← Finset.mul_sum,sum_g]
  rw [h,Fintype.card_fin,Nat.mul_comm Q 116] at a
  omega

theorem other_first (hq : 800000 ≤ Q) (hk : K+72=36*Q) (f : Fin K ↪ Rows Q) :
    7*K-116*Q ≤ ∑ i, (12-group (f i).1) := by
  have b := first_cost (f.trans (flip Q).toEmbedding)
  have h : 7*K-116*Q = (6*K-116*Q) + ∑ _ : Fin K, 1 := by simp; omega
  rw [h]
  apply le_trans (Nat.add_le_add_right b _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change group (flip Q (f i)).1 + 1 ≤ _
  rw [reflect_group]
  have := (bounds (f i).1).1
  omega

theorem exponent_cost (f : Fin K ↪ Rows Q) :
    shared Q K ≤ ∑ i, remExp (f i) := by
  have a := Sharp.floor_sum f (fun x => place x.1*Q+x.2.val) (4*Q)
  rw [Fintype.card_fin,total_def] at a
  simp only [remExp,← Finset.mul_sum]
  unfold shared pay
  apply Nat.sub_le_iff_le_add.mpr
  linarith

theorem other_cost (f : Fin K ↪ Rows Q) :
    shared Q K ≤ ∑ i, (spanE Q-remExp (f i)) := by
  refine (exponent_cost (f.trans (flip Q).toEmbedding)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  change remExp (flip Q (f i)) ≤ _
  rw [remExp,reflect_place,remExp,spanE,Nat.sub_mul]
  have a := Nat.mul_le_mul_right Q (show place (f i).1+1 ≤ 8 from (bounds (f i).1).2.1)
  rw [Nat.add_mul] at a
  change 16*(7*Q-place (f i).1*Q+(f i).2.rev.val) ≤ _
  rw [Fin.val_rev]
  omega

def common (Q K : ℕ) (c : GaussianInt) :=
  (J^(shared Q K) * star J^(shared Q K)) * star c^(6*K-116*Q) * c^(7*K-116*Q)

theorem numerator_prod (hq : 800000 ≤ Q) (hk : K+72=36*Q)
    (c : GaussianInt) (f : Fin K ↪ Rows Q) :
    common Q K c ∣ ∏ i, numerator c (f i) := by
  simp only [numerator,common,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  apply dvd_mul_of_dvd_right
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (pow_dvd_pow J (exponent_cost f)) (pow_dvd_pow (star J) (other_cost f)))
    (pow_dvd_pow (star c) (first_cost f))) (pow_dvd_pow c (other_first hq hk f))

theorem shared_divisor (hq : 800000 ≤ Q) (hk : K+72=36*Q)
    (c : GaussianInt) (f : Col K ↪ Rows Q) :
    common Q K c ∣ ((integral Q K c).submatrix f id).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  let g : Fin K ↪ Rows Q := Function.Embedding.inr.trans (σ.toEmbedding.trans f)
  apply (numerator_prod hq hk c g).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact dvd_mul_right _ _

end
end OMA.A274721.Bands
