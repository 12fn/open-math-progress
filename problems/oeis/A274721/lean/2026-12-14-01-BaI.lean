import BaH
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

def swap : Equiv.Perm Cell := Equiv.sumComm _ _
def flip (Q : ℕ) : Equiv.Perm (Rows Q) := Equiv.prodCongr swap Fin.revPerm

theorem si (a : Fin 36) : swap (.inl a) = .inr a := rfl
theorem sj (a : Fin 36) : swap (.inr a) = .inl a := rfl

theorem reflect_group (r : Rows Q) : group (flip Q r).1 = 11-group r.1 := by
  have h := bounds (swap r.1)
  change group (swap r.1) = _
  cases hr : r.1 <;> rw [hr] at h <;>
    simp only [group,si,sj,
      Sum.elim_inl,Sum.elim_inr] at *; omega

theorem reflect_place (r : Rows Q) : place (flip Q r).1 = 7-place r.1 := by
  have h := bounds (swap r.1)
  change place (swap r.1) = _
  cases hr : r.1 <;> rw [hr] at h <;>
    simp only [place,si,sj,
      Sum.elim_inl,Sum.elim_inr] at *; omega

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumN f i + f i

theorem sumN_sum (f : ℕ → ℕ) (n : ℕ) :
    (∑ i : Fin n, f i.val) = sumN f n := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [Finset.sum_range_succ,ih,sumN]

theorem sum_g : ∑ a : Cell, (6-group a) = 116 := by
  simp only [Fintype.sum_sum_type,group,Sum.elim_inl,Sum.elim_inr]
  rw [sumN_sum (fun h => 6-jump h),
    sumN_sum (fun h => 6-(11-jump h))]
  decide +kernel

theorem sum_p : ∑ a : Cell, (7-2*place a) = 112 := by
  simp only [Fintype.sum_sum_type,place,Sum.elim_inl,Sum.elim_inr]
  rw [sumN_sum (fun h => 7-2*off h),
    sumN_sum (fun h => 7-2*(7-off h))]
  decide +kernel

theorem sum_c : ∑ a : Cell, (if place a < 4 then 1 else 0 : ℕ) = 36 := by
  simp only [Fintype.sum_sum_type,place,Sum.elim_inl,Sum.elim_inr]
  refine (congrArg₂ (· + ·) (sumN_sum (fun h => if off h < 4 then 1 else 0) 36)
    (sumN_sum (fun h => if 7-off h < 4 then 1 else 0) 36)).trans ?_
  decide +kernel

theorem band_def (p Q : ℕ) :
    2 * (∑ v : Fin Q, (4*Q-(p*Q+v.val))) =
      (7-2*p)*(Q*Q) + (if p < 4 then 1 else 0)*Q := by
  by_cases h : p < 4
  · have h1 := Nat.mul_le_mul_right Q (show p+1 ≤ 4 from h)
    rw [Nat.add_mul] at h1
    have e : ∑ v : Fin Q, (4*Q-(p*Q+v.val)) =
        ∑ v : Fin Q, ((3*Q-p*Q)+(Q-v.val)) := by
      apply Finset.sum_congr rfl
      intro v _
      omega
    rw [e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,if_pos h]
    have a := Sharp.range_sum Q Q le_rfl
    rw [Nat.mul_add,two_mul (∑ v : Fin Q, (Q-v.val)),a,Nat.mul_sub,Nat.sub_mul]
    have b := Nat.mul_le_mul_right (Q*Q) (show 2*p ≤ 7 by omega)
    have c := Nat.mul_le_mul_left Q (show p*Q ≤ 3*Q by omega)
    have t : 2*p*(Q*Q)=2*(Q*(p*Q)) := by ring
    have u : Q*(3*Q)=3*(Q*Q) := by ring
    rw [Nat.mul_add Q Q 1]
    omega
  · have a := Nat.mul_le_mul_right Q (le_of_not_gt h)
    have b (v : Fin Q) : 4*Q-(p*Q+v.val)=0 := by omega
    simp [b,h,show 7-2*p=0 by omega]

theorem total_def (Q : ℕ) :
    ∑ r : Rows Q, (4*Q-(place r.1*Q+r.2.val)) = 56*(Q*Q)+18*Q := by
  rw [Fintype.sum_prod_type]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Finset.mul_sum]
  simp only [band_def,Finset.sum_add_distrib,← Finset.sum_mul,sum_p,sum_c]
  omega

end
end OMA.A274721.Bands
