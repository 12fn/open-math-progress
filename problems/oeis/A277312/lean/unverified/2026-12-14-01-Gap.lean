import Gband
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def bandIndex (d q : ℕ) := Nat.log bandBase ((q-1)/d) + 1

set_option maxRecDepth 5000 in
lemma band_sum {d i : ℕ} (hd : 0 < d) {S : Finset ℕ}
    (h : ∀ q ∈ S, q.Prime ∧ d ∣ q-1 ∧ bandIndex d q = i+1) :
    mass S ≤ 10 * bandBase / d.totient * ((i+1:ℕ):ℝ)⁻¹ := by
  let j := fun q : ℕ => (q-1)/d
  have hj (q : ℕ) (hq : q ∈ S) : d*j q+1 = q := by
    obtain ⟨hp,hq,_⟩ := h q hq
    unfold j
    rw [Nat.mul_div_cancel' hq,Nat.sub_add_cancel hp.one_lt.le]
  have hb := base_ge
  have hl (q : ℕ) (hq : q ∈ S) :
      bandBase^i ≤ j q ∧ j q < bandBase^(i+1) := by
    have he := hj q hq
    have hp := (h q hq).1.one_lt
    have hx : j q ≠ 0 := by intro h0; rw [h0,mul_zero] at he; omega
    have hi : Nat.log bandBase (j q) = i := Nat.succ.inj (h q hq).2.2
    rw [← hi]
    exact ⟨Nat.pow_log_le_self _ hx,Nat.lt_pow_succ_log_self hb _⟩
  have hi : Set.InjOn j (S : Set ℕ) := by
    intro x hx y hy he
    rw [← hj x hx,← hj y hy,he]
  have hc := band_card (d:=d) (i:=i) hd (S:=S.image j) (by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    exact ⟨(hl q hq).1,(hl q hq).2,(hj q hq).symm ▸ (h q hq).1⟩)
  rw [card_image_of_injOn hi,Nat.cast_pow,pow_succ] at hc
  have ht := Nat.totient_pos.mpr hd
  have hf : (0:ℝ) < bandBase := Nat.cast_pos.mpr (by omega)
  have hm : mass S ≤ ∑ _q ∈ S, 1 / (d * (bandBase:ℝ)^i) := by
    refine sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast (Nat.mul_le_mul_left d (hl q hq).1).trans
      ((Nat.le_succ _).trans_eq (hj q hq))
  refine hm.trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_add_one]
  field_simp
  have hh := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) d.totient)
  rw [mul_assoc _ (ratio d),ratio_totient hd] at hh
  linarith only [hh]

def apPrimes (X d : ℕ) := (Nat.primesLE X).filter (fun q => d ∣ q-1)

set_option maxRecDepth 5000 in
lemma ap_bound {X d : ℕ} (hd : 0 < d) :
    mass (apPrimes X d) ≤ 10 * bandBase / d.totient *
      (1 + Real.log ((Nat.log bandBase X+1:ℕ):ℝ)) := by
  let S := apPrimes X d
  let I := Icc 1 (Nat.log bandBase X+1)
  have hm (q : ℕ) (hq : q ∈ S) : bandIndex d q ∈ I := by
    have hx := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).1
    exact mem_Icc.mpr ⟨Nat.succ_pos _,Nat.succ_le_succ (Nat.log_mono_right
      ((Nat.div_le_self ..).trans ((Nat.sub_le ..).trans hx)))⟩
  have hh := sum_fiberwise_of_maps_to (g:=bandIndex d) hm (fun q => 1/(q:ℝ))
  unfold mass
  rw [← hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_interval (Nat.log bandBase X+1)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum (s:=I) ?_
  rintro (_|i) hi
  · have := (mem_Icc.mp hi).1; omega
  · apply band_sum hd
    intro q hq
    obtain ⟨h,hq⟩ := mem_filter.mp hq
    obtain ⟨hm,hd⟩ := mem_filter.mp h
    exact ⟨(Nat.mem_primesLE.mp hm).2,hd,hq⟩
#print axioms ap_bound
end OMA.A277312
