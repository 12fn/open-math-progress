import Volume
open Finset OMA.S_oeis_a261310

namespace ZeroSpacing

theorem layers {b a : ℕ} (h : a ≤ b) :
    (∑ j ∈ range b, if j < a then 1 else 0) = a := by
  have he : ((range b).filter fun j => j < a) = range a := by
    ext j; simp; omega
  rw [← sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]

theorem count_layer (S : Finset ℕ) (f : ℕ → ℕ) (h e : ℕ) :
    (2*e+1)*(∑ i ∈ S, if h < f i then 1 else 0) ≤ e*(e+1) +
      ∑ i ∈ S, ∑ j ∈ S, if h < min (f i) (f j) then 1 else 0 := by
  let q := ∑ i ∈ S, if h < f i then 1 else 0
  have he : (∑ i ∈ S, ∑ j ∈ S, if h < min (f i) (f j) then 1 else 0) = q*q := by
    unfold q
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [lt_min_iff]
    split_ifs <;> simp_all
  rw [he]
  change (2*e+1)*q ≤ _
  rcases le_or_gt q e with hh|hh
  · nlinarith
  · nlinarith

theorem count_overlap (S : Finset ℕ) (f : ℕ → ℕ) (b e : ℕ) (hf : ∀ i ∈ S, f i ≤ b) :
    (2*e+1)*(∑ i ∈ S, f i) ≤ e*(e+1)*b +
      ∑ i ∈ S, ∑ j ∈ S, min (f i) (f j) := by
  have hs := sum_le_sum (s:=range b) (fun h _ => count_layer S f h e)
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_comm b,sum_comm] at hs
  have h₁ : (∑ i ∈ S, ∑ h ∈ range b, if h < f i then 1 else 0) = ∑ i ∈ S, f i :=
    sum_congr rfl (fun i hi => layers (hf i hi))
  rw [h₁,sum_comm (s:=range b)] at hs
  have h₂ : (∑ i ∈ S, ∑ h ∈ range b, ∑ j ∈ S, if h < min (f i) (f j) then 1 else 0) =
      ∑ i ∈ S, ∑ j ∈ S, min (f i) (f j) := by
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => layers ((min_le_left _ _).trans (hf i hi)))
  rwa [h₂] at hs

theorem common_product {S : Finset ℕ} {f : ℕ → ℕ} {M : ℕ} (e : ℕ)
    (hm : M ≠ 0) (hf : ∀ i ∈ S, f i ∣ M) :
    (∏ i ∈ S, f i)^(2*e+1) ∣ M^(e*(e+1)) * ∏ i ∈ S, ∏ j ∈ S, Nat.gcd (f i) (f j) := by
  have hp (i) (hi : i ∈ S) : f i ≠ 0 := by
    intro he
    have := hf i hi
    rw [he,zero_dvd_iff] at this
    contradiction
  have hg (i) (hi : i ∈ S) (j : ℕ) (_ : j ∈ S) : Nat.gcd (f i) (f j) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hp i hi))).ne'
  have h1 := prod_ne_zero_iff.mpr hp
  have h2 (i) (hi : i ∈ S) := prod_ne_zero_iff.mpr (hg i hi)
  have h3 := prod_ne_zero_iff.mpr h2
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ h1) (mul_ne_zero (pow_ne_zero _ hm) h3)).mp
  apply Finsupp.le_def.mpr
  intro p
  rw [Nat.factorization_pow,Nat.factorization_mul (pow_ne_zero _ hm) h3,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
    Nat.factorization_prod_apply hp,Nat.factorization_prod_apply h2]
  apply le_trans (count_overlap S (fun i => (f i).factorization p) (M.factorization p) e
    (fun i hi => Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd (hp i hi) hm).mpr (hf i hi)) p))
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i hi
  rw [Nat.factorization_prod_apply (hg i hi)]
  apply sum_le_sum
  intro j hj
  rw [Nat.factorization_gcd (hp i hi) (hp j hj)]
  exact le_rfl


theorem diagonal {S : Finset ℕ} {f : ℕ → ℕ} {e T : ℕ}
    (hs : S.card=2*e+1) (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.gcd (f i) (f j) ≤ T) :
    (∏ i ∈ S, ∏ j ∈ S, Nat.gcd (f i) (f j)) ≤ T^(2*e*(2*e+1)) * ∏ i ∈ S, f i := by
  have hj (i : ℕ) (hi : i ∈ S) : (∏ j ∈ S, Nat.gcd (f i) (f j)) ≤ T^(2*e)*f i := by
    rw [← prod_erase_mul S _ hi, Nat.gcd_self]
    apply Nat.mul_le_mul_right
    have hx := prod_le_prod' (s:=S.erase i) (fun j hj =>
      hg i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1))
    rwa [prod_const,card_erase_of_mem hi,hs,Nat.add_sub_cancel] at hx
  have hv := prod_le_prod' hj
  rwa [prod_mul_distrib,prod_const,hs,← pow_mul] at hv

theorem pack_common {S : Finset ℕ} {f : ℕ → ℕ} {M e T U : ℕ}
    (he : 0 < e) (hm : M ≠ 0) (hs : S.card=2*e+1)
    (hf : ∀ i ∈ S, f i ∣ M) (hu : ∀ i ∈ S, U ≤ f i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.gcd (f i) (f j) ≤ T) :
    U^(4*e+2) ≤ M^(e+1)*T^(4*e+2) := by
  let P := ∏ i ∈ S, f i
  have hp : 0 < P := prod_pos (fun i hi => Nat.pos_of_dvd_of_pos (hf i hi) (Nat.pos_of_ne_zero hm))
  have hprod : P^(2*e+1) ≤ M^(e*(e+1))*(T^(2*e*(2*e+1))*P) := by
    have h1 : 0 < ∏ i ∈ S, ∏ j ∈ S, Nat.gcd (f i) (f j) := by
      apply prod_pos
      intro i hi
      apply prod_pos
      intro j _
      exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (hf i hi) (Nat.pos_of_ne_zero hm))
    exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hm) _) h1)
      (common_product e hm hf)).trans (Nat.mul_le_mul_left _ (diagonal hs hg))
  have h1 : P^(2*e) ≤ M^(e*(e+1))*T^(2*e*(2*e+1)) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rwa [mul_assoc,← pow_succ]
  have h2 : U^(2*e+1) ≤ P := by
    have := prod_le_prod' hu
    rwa [prod_const,hs] at this
  have hv : (U^(4*e+2))^e ≤ (M^(e+1)*T^(4*e+2))^e := by
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,
      show (4*e+2)*e=(2*e+1)*(2*e) by ring,pow_mul,mul_comm (e+1) e,
      mul_comm (2*e+1) (2*e)]
    exact (Nat.pow_le_pow_left h2 _).trans h1
  exact le_of_not_gt (fun hh => not_lt_of_ge hv (Nat.pow_lt_pow_left hh he.ne'))

theorem pack_jumps {b n e M U : ℕ} {S : Finset ℕ}
    (he : 0 < e) (hm : M ≠ 0) (hs : S.card=2*e+1) (hi : S ⊆ events b n)
    (hf : ∀ i ∈ S, g i ∣ M) (hu : ∀ i ∈ S, U ≤ g i) :
    U^(4*e+2) ≤ M^(e+1)*(T b n)^(4*e+2) := by
  apply pack_common he hm hs hf hu
  intro i h1 j h2 hn
  have := (mem_events.mp (hi h1)).1
  have := (mem_events.mp (hi h2)).1
  have hd := Nat.gcd_dvd_left (g i) (g j)
  have hd' := Nat.gcd_dvd_right (g i) (g j)
  unfold T
  rcases lt_or_gt_of_ne hn with h|h
  · have := spacing_dvd hd hd' h; omega
  · have := spacing_dvd hd' hd h; omega

end ZeroSpacing

