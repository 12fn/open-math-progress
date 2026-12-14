import Reverse
open OMA.S_oeis_a259899
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Uniform
lemma large_first {L d a : ℝ} (h : (10^128)^16 ≤ L+d) (hl : 0 ≤ L) (_ha : 0 < a)
    (h₁ : 0.08 < (L^2+10)*a) (h₂ : (L+d)^2*a < 0.42) : huge ≤ L := by
  by_contra! he
  have hm : (0.42:ℝ)*(huge^2+10) < 0.08*((10^128)^16)^2 := by norm_num [huge]
  have hp := pow_le_pow_left₀ hl he.le 2
  have hq := pow_le_pow_left₀ (by positivity) h 2
  have hr := mul_lt_mul_of_pos_left h₁ (show 0 < (L+d)^2 by have : 0 < L+d := lt_of_lt_of_le (by positivity) h; positivity)
  have hs := mul_lt_mul_of_pos_left h₂ (show 0 < L^2+10 by positivity)
  linarith only [hm,hp,hq,hr,hs]

theorem lower (L d : ℕ) (hl : 3 ≤ L) : -3 ≤ third L d := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  by_contra! he
  let a := r (K^2) L+1
  let b := r (K^2) (L+d)
  let c := r (K^2) (L+2*d)+1
  let u := r (K^2) (L+3*d)
  have hs : a+3*c ≤ 3*b+u := by
    have h' : (third L d:ℝ) ≤ -4 := by exact_mod_cast (by omega : third L d ≤ -4)
    rw [identity (K^2)] at h'
    unfold a b c u
    linarith
  have ha : 0 < a := right_positive hk hm hl
  have hc : 0 < c := right_positive hk hm (by omega)
  have hab : b < a := by
    by_contra! h
    have h' := (forward_order hk hm (by omega) (by omega) (show r (K^2) L+1 ≤ r (K^2) (L+d) from h)).2
    omega
  have hcu : u < c := by
    by_contra! h
    unfold c u at h
    have h' := (forward_order hk hm (by omega) (by omega) h).2
    omega
  have hb : c < b := by linarith only [hs,hab,hcu]
  have hbc : r (K^2) (L+2*d)+1 ≤ r (K^2) (L+d) := hb.le
  obtain ⟨hm₁,hm₂⟩ := forward_order hk hm (by omega) (by omega) hbc
  have hd := (size hm₁ (by omega : (L+d)+Dual.D < (L+d)+3*d)).2
  have hv : ((L:ℝ)+d)^2*b < 0.105 := by
    simpa only [Nat.cast_add,b] using left_small hk hm (by omega : 3 ≤ L+d)
  have hw : ((L:ℝ)+d)^2*u < 0.105 := by
    by_cases hu : 0 ≤ u
    · rw [← Nat.cast_add]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr; omega) hu)
        (left_small hk hm (by omega : 3 ≤ L+3*d))
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hu)).trans_lt (by norm_num)
  have ht : ((L:ℝ)+d)^2*(a+3*c) < 0.42 := by
    linarith only [hv,hw,mul_le_mul_of_nonneg_left hs (sq_nonneg ((L:ℝ)+d))]
  have hL := large_first (L := L) (d := d) (by
    rw [← Nat.cast_add,show ((10:ℝ)^128)^16 = 10^2048 by rw [← pow_mul]]
    exact_mod_cast hm₁) (Nat.cast_nonneg _) ha (first_lower hk hm hl) (by
      linarith only [ht,mul_nonneg (sq_nonneg ((L:ℝ)+d)) hc.le])
  have hg := area0_bound (Nat.cast_nonneg (α := ℝ) L) hd ha (hc.trans hb) hc ht hv
  obtain ⟨z,hz⟩ := area0 (K^2) L d
  have hh : |(z:ℝ)| < 1 := by rw [hz]; exact hg
  have hz' : |z| < 1 := by exact_mod_cast hh
  rw [abs_lt] at hz'
  rw [show z = 0 by omega,Int.cast_zero] at hz
  obtain ⟨t,hct⟩ := common hk hm
  have hx := (transport hk hm hl le_rfl hct).2
  have hy := (transport hk hm hl (by omega : L ≤ L+d) hct).1
  have h₃ := (transport hk hm hl (by omega : L ≤ L+2*d) hct).2
  push_cast at hy h₃
  exact curved0 hL hd hct.1 hx hy h₃ hz.symm

theorem upper (L d : ℕ) (hl : 3 ≤ L) : third L d ≤ 4 := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  by_contra! h
  have he : (5:ℝ) ≤ third L d := by exact_mod_cast (by omega : 5 ≤ third L d)
  rw [identity (K^2)] at he
  have aux (J : ℕ) (hh : 3 ≤ J) : r (K^2) J ≤ 0.105 := by
    have hp : (1:ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
    by_contra! ht
    linarith only [ht,left_small hk hm hh,
      le_mul_of_one_le_left (show 0 ≤ r (K^2) J by linarith) (one_le_pow₀ hp (n := 2))]
  linarith only [he,aux L hl,aux (L+2*d) (by omega),right_positive hk hm (by omega : 3 ≤ L+d),
    right_positive hk hm (by omega : 3 ≤ L+3*d)]

end
end HeightSwitch.Four
