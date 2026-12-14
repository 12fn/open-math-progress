import Mathlib
set_option maxHeartbeats 4000000
namespace A066023Investigation

def remPlus (n t : ℤ) : ℤ :=
  35*n^6*t^4-7*n^5*t-21*n^3*t^2-35*n*t^3+21*n^4*t^5+7*n^2*t^6+t^7+2

def remMinus (n t : ℤ) : ℤ :=
  35*n^6*t^4+7*n^5*t-21*n^3*t^2+35*n*t^3-21*n^4*t^5+7*n^2*t^6-t^7+2

lemma remainder_bounds {n t : ℤ} (hn : 2 ≤ n) (ht : 1 ≤ t) (htn : t ≤ n) :
    (0 < remPlus n t ∧ remPlus n t ≤ 86*n^6*t^4) ∧
    (0 < remMinus n t ∧ remMinus n t ≤ 86*n^6*t^4) := by
  have hn0 : 0 ≤ n := by omega
  have ht0 : 0 ≤ t := by omega
  have hn1 : 1 ≤ n := by omega
  have hn13 : n ≤ n^3 := le_self_pow₀ hn1 (by decide)
  have hn35 : n^3 ≤ n^5 := pow_le_pow_right₀ hn1 (by decide)
  have hn56 : n^5 ≤ n^6 := pow_le_pow_right₀ hn1 (by decide)
  have hn46 : n^4 ≤ n^6 := pow_le_pow_right₀ hn1 (by decide)
  have ht14 : t ≤ t^4 := le_self_pow₀ ht (by decide)
  have ht24 : t^2 ≤ t^4 := pow_le_pow_right₀ ht (by decide)
  have ht34 : t^3 ≤ t^4 := pow_le_pow_right₀ ht (by decide)
  have b1 : n^5*t ≤ n^5*t^4 := mul_le_mul_of_nonneg_left ht14 (by positivity)
  have b2 : n^3*t^2 ≤ n^5*t^4 := by gcongr
  have b3 : n*t^3 ≤ n^5*t^4 := by
    exact mul_le_mul (hn13.trans hn35) ht34 (by positivity) (by positivity)
  have b5 : n^4*t^5 ≤ n^5*t^4 := by
    calc n^4*t^5 = (n^4*t^4)*t := by ring
         _ ≤ (n^4*t^4)*n := mul_le_mul_of_nonneg_left htn (by positivity)
         _ = n^5*t^4 := by ring
  have b6 : n^2*t^6 ≤ n^6*t^4 := by
    have hpow := pow_le_pow_left₀ ht0 htn 2
    calc n^2*t^6 = (n^2*t^4)*t^2 := by ring
         _ ≤ (n^2*t^4)*n^2 := mul_le_mul_of_nonneg_left hpow (by positivity)
         _ = n^4*t^4 := by ring
         _ ≤ n^6*t^4 := mul_le_mul_of_nonneg_right hn46 (by positivity)
  have b7 : t^7 ≤ n^5*t^4 := by
    have hpow := pow_le_pow_left₀ ht0 htn 3
    calc t^7 = t^4*t^3 := by ring
         _ ≤ t^4*n^3 := mul_le_mul_of_nonneg_left hpow (by positivity)
         _ ≤ t^4*n^5 := mul_le_mul_of_nonneg_left hn35 (by positivity)
         _ = n^5*t^4 := by ring
  have bU : n^5*t^4 ≤ n^6*t^4 := mul_le_mul_of_nonneg_right hn56 (by positivity)
  have bT : 1 ≤ n^6*t^4 := by
    have hN : 1 ≤ n^6 := one_le_pow₀ hn1
    have hT : 1 ≤ t^4 := one_le_pow₀ ht
    nlinarith
  have u0 : 0 < n^5*t^4 := mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have lower : 0 < 35*n^6*t^4-63*n^5*t^4 := by
    have h := mul_pos (by omega : 0 < 35*n-63) u0
    nlinarith
  have z1 : 0 ≤ n^5*t := by positivity
  have z2 : 0 ≤ n^3*t^2 := by positivity
  have z3 : 0 ≤ n*t^3 := by positivity
  have z5 : 0 ≤ n^4*t^5 := by positivity
  have z6 : 0 ≤ n^2*t^6 := by positivity
  have z7 : 0 ≤ t^7 := by positivity
  dsimp [remPlus,remMinus]
  constructor <;> constructor <;> nlinarith

lemma square_plus_strip {n t : ℤ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hsize : 100*t^4 < n) : ¬ n^7+1 ∣ (n^2+t)^7+1 := by
  have ht4 : t ≤ t^4 := le_self_pow₀ ht (by decide)
  have htn : t ≤ n := by nlinarith [show 0 ≤ t^4 by positivity]
  obtain ⟨⟨hpos,hupper⟩,_⟩ := remainder_bounds hn ht htn
  intro hd
  have hR : n^7+1 ∣ remPlus n t := by
    have h := dvd_sub hd (dvd_mul_right (n^7+1) (n^7-1+7*n^5*t+21*n^3*t^2+35*n*t^3))
    have hid : (n^2+t)^7+1-(n^7+1)*(n^7-1+7*n^5*t+21*n^3*t^2+35*n*t^3) = remPlus n t := by
      dsimp [remPlus]; ring
    rwa [hid] at h
  have hscale := mul_lt_mul_of_pos_right hsize (show 0 < n^6 by positivity)
  have hsmall : remPlus n t < n^7+1 := by nlinarith [show 0 ≤ n^6*t^4 by positivity]
  have := Int.le_of_dvd hpos hR
  omega

lemma square_minus_strip {n t : ℤ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hsize : 100*t^4 < n) : ¬ n^7+1 ∣ (n^2-t)^7+1 := by
  have ht4 : t ≤ t^4 := le_self_pow₀ ht (by decide)
  have htn : t ≤ n := by nlinarith [show 0 ≤ t^4 by positivity]
  obtain ⟨_,⟨hpos,hupper⟩⟩ := remainder_bounds hn ht htn
  intro hd
  have hR : n^7+1 ∣ remMinus n t := by
    have h := dvd_sub hd (dvd_mul_right (n^7+1) (n^7-1-7*n^5*t+21*n^3*t^2-35*n*t^3))
    have hid : (n^2-t)^7+1-(n^7+1)*(n^7-1-7*n^5*t+21*n^3*t^2-35*n*t^3) = remMinus n t := by
      dsimp [remMinus]; ring
    rwa [hid] at h
  have hscale := mul_lt_mul_of_pos_right hsize (show 0 < n^6 by positivity)
  have hsmall : remMinus n t < n^7+1 := by nlinarith [show 0 ≤ n^6*t^4 by positivity]
  have := Int.le_of_dvd hpos hR
  omega


lemma square_not_root {n : ℤ} (hn : 2 ≤ n) : ¬ n^7+1 ∣ (n^2)^7+1 := by
  intro hd
  have h := dvd_sub hd (dvd_mul_right (n^7+1) (n^7-1))
  have hid : (n^2)^7+1-(n^7+1)*(n^7-1) = 2 := by ring
  rw [hid] at h
  have hb := Int.le_of_dvd (by decide : (0:ℤ)<2) h
  have hp : 1 < n^7 := one_lt_pow₀ (by omega : 1 < n) (by decide)
  omega

lemma square_fourth_power_gap {n m : ℕ} (hn : 1 < n)
    (hd : n^7+1 ∣ m^7+1) : (n:ℤ) ≤ 100*((m:ℤ)-(n:ℤ)^2)^4 := by
  by_contra! hsize
  have hnz : (2:ℤ) ≤ n := by exact_mod_cast hn
  have hdz : (n:ℤ)^7+1 ∣ (m:ℤ)^7+1 := by exact_mod_cast hd
  by_cases heq : (m:ℤ) = (n:ℤ)^2
  · rw [heq] at hdz
    exact square_not_root hnz hdz
  by_cases hless : (n:ℤ)^2 < m
  · let t : ℤ := (m:ℤ)-(n:ℤ)^2
    have ht : 1 ≤ t := by dsimp [t]; omega
    have htSize : 100*t^4 < (n:ℤ) := hsize
    have hbad := square_plus_strip hnz ht htSize
    have he : (n:ℤ)^2+t=m := by dsimp [t]; ring
    rw [he] at hbad
    exact hbad hdz
  · let t : ℤ := (n:ℤ)^2-(m:ℤ)
    have ht : 1 ≤ t := by dsimp [t]; omega
    have htSize : 100*t^4 < (n:ℤ) := by
      have he : t^4 = ((m:ℤ)-(n:ℤ)^2)^4 := by dsimp [t]; ring
      rwa [he]
    have hbad := square_minus_strip hnz ht htSize
    have he : (n:ℤ)^2-t=m := by dsimp [t]; ring
    rw [he] at hbad
    exact hbad hdz

end A066023Investigation
#print axioms A066023Investigation.square_fourth_power_gap
