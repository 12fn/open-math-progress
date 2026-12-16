import Alower
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def goodD (A B C r d : ℕ) : Prop :=
  d ≤ r ∧ Nat.Coprime d A ∧ (A*r+B) ≡ C [MOD d]

instance (A B C r d : ℕ) : Decidable (goodD A B C r d) := by
  unfold goodD; infer_instance

lemma inv_interval (Y : ℕ) : (∑ i ∈ Icc 1 Y, (i:ℝ)⁻¹) ≤ 1 + Real.log Y := by
  have h := harmonic_le_one_add_log Y
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

lemma residue_weight (Y A B C : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ r ∈ (Icc 1 Y).filter (fun r => goodD A B C r d), (r:ℝ)⁻¹) ≤
      (d:ℝ)⁻¹ * (1 + Real.log Y) := by
  let s := (Icc 1 Y).filter (fun r => goodD A B C r d)
  have hinj : Set.InjOn (fun r => r/d) ↑s := by
    intro r hr t ht he
    obtain ⟨_,_,hc,ha⟩ := mem_filter.mp hr
    have hb : A*t+B ≡ C [MOD d] := (mem_filter.mp ht).2.2.2
    have hh : r ≡ t [MOD d] :=
      Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one ((ha.trans hb.symm).add_right_cancel' B)
    change r%d = t%d at hh
    change r/d = t/d at he
    exact (Nat.mod_add_div r d).symm.trans (by rw [hh,he,Nat.mod_add_div])
  have hsub : s.image (fun r => r/d) ⊆ Icc 1 Y := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨hm,hdr,_⟩ := mem_filter.mp hr
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by simpa),
      (Nat.div_le_self ..).trans (mem_Icc.mp hm).2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (inv_interval Y))
      (by positivity : 0 ≤ (d:ℝ)⁻¹))
  rw [sum_image hinj,mul_sum]
  apply sum_le_sum
  intro r hr
  have h1 : 1 ≤ r/d := (Nat.le_div_iff_mul_le hd).mpr (by
    simpa using (mem_filter.mp hr).2.1)
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.mul_div_le r d)

def rareLine (Y J A B C : ℕ) :=
  (Icc 1 Y).filter fun r => 2^J ≤ ((Icc 1 Y).filter (goodD A B C r)).card

lemma rare_weight (Y J A B C : ℕ) :
    (2:ℝ)^J * (∑ r ∈ rareLine Y J A B C, (r:ℝ)⁻¹) ≤ (1+Real.log Y)^2 := by
  let t := Icc 1 Y
  let f := fun r d => if goodD A B C r d then (r:ℝ)⁻¹ else 0
  have h1 (r : ℕ) (hr : r ∈ rareLine Y J A B C) :
      (2:ℝ)^J * (r:ℝ)⁻¹ ≤ ∑ d ∈ t, f r d := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_filter.mp hr).2) (by positivity)
  rw [mul_sum]
  refine (sum_le_sum h1).trans ?_
  have h2 : rareLine Y J A B C ⊆ t := filter_subset _ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg h2 (fun _ _ _ =>
    sum_nonneg fun _ _ => by unfold f; split <;> positivity)) ?_
  rw [sum_comm]
  have h3 (d : ℕ) (hd : d ∈ t) :
      ∑ r ∈ t, f r d ≤ (d:ℝ)⁻¹ * (1 + Real.log Y) := by
    unfold f; rw [← sum_filter]
    exact residue_weight Y A B C (mem_Icc.mp hd).1
  refine (sum_le_sum h3).trans ?_
  rw [← sum_mul,sq]
  exact mul_le_mul_of_nonneg_right (inv_interval Y) (by linarith [log_nat_nonneg Y])

#print axioms rare_weight
