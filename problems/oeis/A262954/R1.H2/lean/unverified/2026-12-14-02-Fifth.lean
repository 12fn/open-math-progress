import ForceLine
namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem Factor.fifth (f : Factor n Z p) (hz : 1 < Z) (hs : (4*(Z*H))^4 ≤ n) :
    2*H ≤ p^5 := by
  have hp := f.prime.pos
  have hz' : 0 < Z := by omega
  have he : (↑(8*n+1:ℕ):ℝ) ≤ ((Z:ℝ)*p^5)^4 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
    rw [Nat.cast_ofNat,Nat.cast_ofNat]
    have hlo := f.sharp
    unfold unit at hlo
    linarith only [hlo,Real.log_nonneg (by exact_mod_cast hz.le : (1:ℝ) ≤ Z)]
  have hh : 8*n+1 ≤ (Z*p^5)^4 := by exact_mod_cast he
  have h₀ := (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp (hs.trans ((show n ≤ 8*n+1 by omega).trans hh))
  apply Nat.le_of_mul_le_mul_left _ hz'
  nlinarith

theorem Factor.count (f : Factor n Z p) :
    (blocked n (p^3)).card ≤ 4 := by
  have hp := f.prime
  have ho : p ≠ 2 := by have := f.red; omega
  rw [pow_succ,Local.unique_lift hp ho f.coprime (dvd_pow_self _ (by decide)) (pow_pos hp.pos _),
    sq,Local.unique_lift hp ho f.coprime (dvd_refl _) hp.pos]
  exact (block_valid hp ho).2.1


theorem Factor.few (f : Factor n Z p) (hz : 1 < Z)
    (hs : (4*(Z*H))^4 ≤ n) (m k : ℕ) :
    #{i ∈ line H m k | p^3 ∣ residual n i} ≤ 4*p^2 := by
  have hn := MainWeight.size_of_gap hz hs
  have hp := f.prime.pos
  let B := blocked n (p^3) ×ˢ range (p^2)
  have hc : B.card ≤ 4*p^2 := by
    unfold B
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ f.count
  apply le_trans _ hc
  refine card_le_card_of_injOn (fun i => (point n i % p^3,point n i / p^3)) ?_ ?_
  · intro i hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    have hh := mem_range.mp (mem_filter.mp hi).1
    refine mem_product.mpr ⟨(block_iff (by positivity : 0 < p^3) (phase_spec hn hh).1).mpr hd,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_)⟩
    rw [← pow_add]
    exact lt_of_lt_of_le (by unfold point phase;split <;> omega) (f.fifth hz hs)
  intro i _ l _ h
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  have he := Nat.mod_add_div (point n i) (p^3)
  rw [ha,hb,Nat.mod_add_div] at he
  unfold point at he
  omega

theorem Factor.grow (f : Factor n Z p) (hd : 0 < d) :
    (blocked n (d*p)).card ≤ 4*(blocked n d).card := by
  have hp := f.prime
  have ho : p ≠ 2 := by have := f.red;omega
  by_cases hh : p ∣ d
  · rw [Local.unique_lift hp ho f.coprime hh hd]
    omega
  rw [Local.blocked_mul hd hp.pos (hp.coprime_iff_not_dvd.mpr hh).symm,mul_comm]
  exact Nat.mul_le_mul_right _ (block_valid hp ho).2.1

open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

theorem on_spec (f : Factor n Z p) (hd : d ∈ on Z p X) :
    d/p ∈ roughSet Z X ∧ d/p*p=d := by
  obtain ⟨hd,h⟩ := mem_filter.mp hd
  obtain ⟨h₁,h₂,h₃⟩ := mem_rough.mp hd
  have hv : p ∣ d := not_not.mp (mt f.prime.coprime_iff_not_dvd.mpr h)
  exact ⟨mem_rough.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hv) f.prime.pos,
    (Nat.div_le_self ..).trans h₂,rough_of_dvd h₃ (Nat.div_dvd_of_dvd hv)⟩,Nat.div_mul_cancel hv⟩


theorem Factor.lines (f : Factor n Z p) (hz : 1 < Z) (hs : (4*(Z*H))^4 ≤ n)
    (hm : p^2 ∣ m) (hk : k < m) : (line H m k).card ≤ p^3 := by
  have hl := f.fifth hz hs
  rw [show p^5=p^2*p^3 by ring] at hl
  have ht := Nat.mul_le_mul_right (p^3) (Nat.le_of_dvd (show 0 < m by omega) hm)
  have hc := (abs_le.mp (line_error H hk)).2
  have hp : 2 ≤ p^3 := f.prime.two_le.trans (Nat.le_self_pow (by decide) _)
  have hv : H/(m:ℚ) ≤ (p:ℚ)^3/2 := by
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < m by omega)) (by norm_num)]
    exact_mod_cast (by rw [mul_comm (p^3),mul_comm H];omega : H*2 ≤ p^3*m)
  have h : ((line H m k).card:ℚ) ≤ (p:ℚ)^3 := by
    linarith only [hc,hv,show (2:ℚ) ≤ (p:ℚ)^3 by exact_mod_cast hp]
  exact_mod_cast h

end
end A262954.LongLine
