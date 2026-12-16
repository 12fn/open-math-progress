import Concentrate
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open Sift (share_coprime badCount badOrder bad_even log_factorization)

def rough (n t a : ℕ) := survivors n (extent t) (small (t^92)) 5 a

lemma loss198 : lo 198 = 9877576619176331 := by decide +kernel

lemma rough_bound : ∀ᶠ t : ℕ in atTop, ∀ n a : ℕ,
    (t:ℝ)^455 / 100 ≤ (rough n t a).card := by
  have hp : Tendsto (fun t : ℕ => t^92) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hp.eventually bootstrapped,scaled_log 368 40,
    eventually_ge_atTop 200000] with t h hl ht
  intro n a
  have hb : 7 ≤ t^92 := (show 7 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)
  have hw := window_small hb
  have hd := density_pos (small_admissible (t^92)) n
  have hw0 : 0 ≤ weight (t^92) (small (t^92)) := by
    linarith [(weight_bounds hw).1,log_large hb]
  have hh := (weighted_density n hw).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 (weight_bounds hw).2 40) hd.le)
  rw [Nat.cast_pow,Real.log_pow] at hh
  push_cast at hh
  rw [show (4:ℝ)*(92*log t) = 368*log t by ring] at hh
  have h1 := hh.trans (mul_le_mul_of_nonneg_left hl hd.le)
  have he : (extent t:ℝ)/↑(5:ℕ) = (t:ℝ)^456 := by
    rw [extent,Nat.cast_mul,Nat.cast_pow];push_cast;ring
  have hl' : (t:ℝ)^455 ≤ mass n (extent t) 5 (t^92) := by
    apply (le_mul_of_one_le_right (by positivity : 0 ≤ (t:ℝ)^455) h1).trans_eq
    rw [mass,he];ring
  have hx : 5 ≤ extent t := Nat.le_mul_of_pos_right _ (by positivity)
  have hle : (↑(198:ℕ):ℝ)*log (↑(t^92:ℕ):ℝ) ≤ 40*log ((extent t:ℝ)/↑(5:ℕ)) := by
    rw [he,Nat.cast_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith [Real.log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast (by omega : 1 ≤ t))]
  have hr := h 198 (mem_Icc.mpr ⟨by decide,by decide⟩)
    n (extent t) 5 a (by decide) hx (share_coprime _) hle false
  have h2 : bot*seq false 198 ≤ 99/100 := by norm_num [bot,Sift.unit,seq,loss198]
  have h3 := hr.trans (mul_le_mul_of_nonneg_left h2 (mass_nn ..))
  simp only [drift,Bool.false_eq_true,if_false] at h3
  unfold rough
  linarith


def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / ↑(20:ℕ))
lemma zeta_root : IsPrimitiveRoot zeta 20 := Complex.isPrimitiveRoot_exp _ (by decide)

def wave (m j : ℕ) := ((zeta^m)^j).re

lemma fold_wave {m : ℕ} (hm : Even m) (hl : m < 20) :
    1 + 2*wave m 1 + 2*wave m 2 + 2*wave m 3 + 2*wave m 4 + wave m 5 =
    if m = 0 then 10 else 0 := by
  let w := zeta^m
  have hw : w^10 = 1 := by
    rw [show w = zeta^m from rfl, ←pow_mul,zeta_root.pow_eq_one_iff_dvd]
    obtain ⟨k,hk⟩ := hm
    omega
  have hpair {a b : ℕ} (h : a+b=10) : (w^b).re = (w^a).re := by
    have h1 : w^a * w^b = 1 := by rw [←pow_add,h,hw]
    have hn : ‖w^a‖ = 1 := by simp [w,norm_pow,zeta_root.norm'_eq_one (by decide)]
    rw [←inv_eq_of_mul_eq_one_right h1,Complex.inv_re,Complex.normSq_eq_norm_sq,hn,one_pow,div_one]
  have hsum : (∑ j ∈ range 10,w^j).re = if m = 0 then 10 else 0 := by
    split
    · rename_i h
      simp [w,h]
    · rename_i h
      have h1 : w ≠ 1 := by
        unfold w
        rw [Ne,zeta_root.pow_eq_one_iff_dvd]
        omega
      have h2 := geom_sum_mul w 10
      rw [hw,sub_self] at h2
      rw [(mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr h1),Complex.zero_re]
  rw [←hsum,Complex.re_sum]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,Complex.one_re,
    hpair (a:=1) (b:=9) rfl,hpair (a:=2) (b:=8) rfl,hpair (a:=3) (b:=7) rfl,
    hpair (a:=4) (b:=6) rfl]
  unfold wave w
  ring


lemma rough_order {m t : ℕ} (ht : 1 < t) (hm : 0 < m) (hle : m ≤ t^1825)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^92 < p) :
    badCount m < 20 := by
  have hpos : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have hu : (badCount m:ℝ)*(92*log t) ≤ log m := by
    rw [badCount,Nat.cast_sum,sum_mul,←log_factorization hm]
    refine sum_le_sum fun p hp => ?_
    have hp0 := (Nat.mem_primeFactors.mp hp).1
    have hp1 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp0.pos)
    unfold badOrder
    split
    · rename_i hc
      have hi : Inert p := ⟨hp0,by unfold chi at hc;split_ifs at hc;omega⟩
      have hh := Real.log_le_log (by positivity : 0 < (t:ℝ)^92)
        (show (t:ℝ)^92 ≤ p by exact_mod_cast (h p hp hi).le)
      rw [Real.log_pow] at hh
      push_cast at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    · simp only [Nat.cast_zero,zero_mul]
      positivity
  have hv := Real.log_le_log (by positivity : 0 < (m:ℝ))
    (show (m:ℝ) ≤ (t:ℝ)^1825 by exact_mod_cast hle)
  rw [Real.log_pow] at hv
  push_cast at hv
  have : (badCount m:ℝ) < 20 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 92*log t)
    linarith
  exact_mod_cast this

lemma bad_pos {m p : ℕ} (hm : 0 < m) (hi : Inert p) (hd : p ∣ m) :
    0 < badCount m := by
  obtain ⟨hp,hp'⟩ := hi
  have hc : chi p = -1 := by unfold chi;split_ifs <;> omega
  refine lt_of_lt_of_le ?_ (single_le_sum (f:=badOrder m) (fun _ _ => Nat.zero_le _)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩))
  rw [badOrder,if_pos hc]
  exact hp.factorization_pos_of_dvd hm.ne' hd

open OMA.S_oeis_a270706
def nonsquare (n a : ℕ) := ∀ i : ℕ, i ≡ a [MOD 5] →
    (shift n (i+1) : ZMod 5) ≠ 0 ∧ ∀ u : ZMod 5, (shift n (i+1) : ZMod 5) ≠ u^2

def countAt (n i : ℕ) := badCount (shift n (i+1)).toNat

lemma at_rough {n t a i : ℕ} (ht : 1 < t) (hn : range_for n t) (ha : nonsquare n a)
    (hi : i ∈ rough n t a) : Even (countAt n i) ∧ countAt n i < 20 ∧
      (countAt n i = 0 → ∃ v, Represents n v ∧ v.1 = i+1) := by
  obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hi
  obtain ⟨hz,hs⟩ := ha i hr
  let m := (shift n (i+1)).toNat
  have hm := positive_window hn.1 hx
  have he : shift n (i+1) = m := by unfold m;omega
  have hm' : 0 < m := by omega
  have hu : m ≤ t^1825 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    have := hn.2
    unfold shift at he
    omega
  refine ⟨bad_even (by have := shift_mod n (i+1);change m % 8 = 1;omega),
    rough_order ht hm' hu ?_,?_⟩
  · intro p hp hp'
    apply outside hb hz hp'
    rw [he];exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
  · intro h
    apply (pair_or_rep hm hb hz hs).resolve_left
    rintro ⟨p,q,hp,_,_,_,_,hd⟩
    have hd' : (p:ℤ) ∣ (m:ℤ) := he ▸ dvd_trans (dvd_mul_right _ _) hd
    exact (bad_pos hm' hp (by exact_mod_cast hd')).ne' h

end
end A270706.Grid
