import OrK
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation
variable {L : ℕ}

theorem first_cost (hl : 10 ≤ L) (he : K = 12*L) (f : Fin K ↪ Lines K) :
    2*K ≤ ∑ i, (f i).1.val := by
  have a := Sharp.floor_sum f (fun x => x.1.val) 6
  have h : (∑ x : Lines K, (6-x.1.val)) = (2*(K/12)+2)*21 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
    congr 1
  rw [h,Fintype.card_fin] at a
  omega

theorem second_cost (hl : 10 ≤ L) (he : K = 12*L) (f : Fin K ↪ Lines K) :
    (8*L-8)*K ≤ 16 * ∑ i, (f i).2.val := by
  have a := Sharp.floor_sum f (fun x => x.2.val) L
  have h : (∑ x : Lines K, (L-x.2.val)) = 6*(L*(L+1)) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    have g := Sharp.range_sum (2*(K/12)+2) L (by omega)
    omega
  rw [h,Fintype.card_fin] at a
  have b := congrArg (fun z => z*L) he
  rw [Nat.sub_mul]
  have t : 8*K ≤ 8*L*K := by
    exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith

def reflect (K : ℕ) : Equiv.Perm (Lines K) := Equiv.prodCongr Fin.revPerm Fin.revPerm

theorem rem_form (hn : n = 32*(K/12)) (r : Lines K) :
    remExp n r = 16*r.2.val + 32*r.1.val := by
  rw [remExp,arg_form hn,Nat.add_sub_cancel]

theorem exponent_cost (hl : 10 ≤ L) (he : K = 12*L)
    (hn : n = 32*(K/12)) (f : Fin K ↪ Lines K) :
    (8*L-8)*K ≤ ∑ i, remExp n (f i) := by
  refine (second_cost hl he f).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [rem_form hn]
  omega

theorem other_cost (hl : 10 ≤ L) (he : K = 12*L)
    (hn : n = 32*(K/12)) (f : Fin K ↪ Lines K) :
    (8*L-8)*K ≤ ∑ i, (spanE K - remExp n (f i)) := by
  refine (second_cost hl he (f.trans (reflect K).toEmbedding)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change 16*(f i).2.rev.val ≤ _
  rw [Fin.val_rev,rem_form hn]
  unfold spanE
  omega

theorem other_first (hl : 10 ≤ L) (he : K = 12*L) (f : Fin K ↪ Lines K) :
    3*K ≤ ∑ i, (12-(f i).1.val) := by
  have b := first_cost hl he (f.trans (reflect K).toEmbedding)
  have h : 3*K = 2*K + ∑ _ : Fin K, 1 := by simp; omega
  rw [h]
  apply le_trans (Nat.add_le_add_right b _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change (f i).1.rev.val+1 ≤ _
  rw [Fin.val_rev]
  omega

end
end OMA.A274721.Rotation
