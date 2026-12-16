import WeightedG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {p a b c d : ℕ} [Fact p.Prime] {Q R S : ℤ[X]} {s t : Multiset ℕ}

lemma Weighs.bottom (h : Weighs p Q a) (hn : Q.coeff 0 ≠ 0) :
    a ≤ p * padicValInt p (Q.coeff 0) := by simpa only [add_zero] using h.1 0 hn

lemma Weighs.side (h : Weighs p Q a) (hd : 0 < s.sum) (hp : s.sum < p^2)
    (he : shifted s = Q*R) :
    ∃ b, Weighs p R b ∧ R.coeff 0 ≠ 0 ∧
      padicValInt p (Q.coeff 0)+padicValInt p (R.coeff 0) = s.sum/p ∧ s.sum+1 ≤ a+b+p := by
  have hz := shifted_zero hd
  rw [he,coeff_mul_zero_idx] at hz
  have hn : Q.coeff 0 * R.coeff 0 ≠ 0 := by rw [hz]; exact neg_ne_zero.mpr (by positivity)
  have hq := left_ne_zero_of_mul hn
  have hr := right_ne_zero_of_mul hn
  obtain ⟨b,hb⟩ := weigh_exists p hr
  refine ⟨b,hb,hr,?_,?_⟩
  · rw [← padicValInt.mul hq hr,hz,val_neg_factorial hp]
  · have hw := h.mul hb hq hr
    rw [← he] at hw
    exact hw.shift_floor

lemma Weighs.first_drop (h : Weighs p Q a) (hn : Q.coeff 0 ≠ 0)
    (hd : 0 < s.sum) (hp : s.sum < p^2) (ht : s.sum=t.sum)
    (he : shifted s = Q*R) (hf : shifted t = Q*S)
    (hdiff : ¬ (p:ℤ)^(s.sum/p) ∣
      (shifted s).coeff (s.sum%p+1) - (shifted t).coeff (s.sum%p+1)) :
    a = p * padicValInt p (Q.coeff 0) := by
  obtain ⟨b,hb,hr,he1,hl⟩ := h.side hd hp he
  obtain ⟨c,hc,hs,hf1,hm⟩ := h.side (ht ▸ hd) (ht ▸ hp) hf
  rw [← ht] at hf1 hm
  have hd0 := shifted_zero hd
  have ht0 := shifted_zero (show 0 < t.sum by omega)
  rw [he,coeff_mul_zero_idx] at hd0
  rw [hf,coeff_mul_zero_idx,← ht,← hd0] at ht0
  have hz := mul_left_cancel₀ hn ht0
  apply le_antisymm (h.bottom hn)
  by_contra! hh
  apply hdiff
  rw [he,hf,← coeff_sub,← mul_sub,coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨i,j⟩ hij
  have hij' : i + j = s.sum%p+1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  change (p : ℤ)^(s.sum/p) ∣ Q.coeff i * (R-S).coeff j
  by_cases hj : j = 0
  · simp [hj,hz]
  have he2 := Nat.div_add_mod s.sum p
  rw [← he1,mul_add] at he2
  have he3 := hb.bottom hr
  have hval : padicValInt p (R.coeff 0) = padicValInt p (S.coeff 0) := by omega
  rw [← he1,pow_add,coeff_sub]
  exact mul_dvd_mul (h.low (by omega)) (dvd_sub (hb.low (by omega)) (hc.low (by omega)))

end
end Granvik
