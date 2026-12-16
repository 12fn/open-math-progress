import Mathlib
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace A066023Investigation

lemma power_chain {n : ℤ} (hn : 1 ≤ n) :
    1 ≤ n^2 ∧ n ≤ n^2 ∧ n^2 ≤ n^3 ∧ n^3 ≤ n^4 ∧ n^4 ≤ n^5 ∧ n^5 ≤ n^6 := by
  have h0 : 0 ≤ n := by omega
  have h2 := mul_le_mul_of_nonneg_left hn h0
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  have h4 := mul_le_mul_of_nonneg_left h3 h0
  have h5 := mul_le_mul_of_nonneg_left h4 h0
  have h6 := mul_le_mul_of_nonneg_left h5 h0
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

lemma square_plus_large {n : ℤ} (hn : 100 ≤ n) : ¬ n^7+1 ∣ (n^2+1)^7+1 := by
  intro hd
  let R := 35*n^6-7*n^5+21*n^4-21*n^3+7*n^2-35*n+3
  have hR : n^7+1 ∣ R := by
    have h := dvd_sub hd (dvd_mul_right (n^7+1) (n^7-1+7*n^5+21*n^3+35*n))
    have hid : (n^2+1)^7+1 - (n^7+1)*(n^7-1+7*n^5+21*n^3+35*n) = R := by
      dsimp [R]
      ring
    rw [hid] at h
    exact h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := power_chain (by omega : 1 ≤ n)
  have hscale := mul_nonneg (show 0 ≤ n-100 by omega) (show 0 ≤ n^6 by positivity)
  have hquad := mul_nonneg (show 0 ≤ n-5 by omega) (show 0 ≤ n by omega)
  have hpos : 0 < R := by dsimp [R]; nlinarith
  have hbound : R < n^7+1 := by dsimp [R]; nlinarith
  have := Int.le_of_dvd hpos hR
  omega

lemma square_minus_large {n : ℤ} (hn : 100 ≤ n) : ¬ n^7+1 ∣ (n^2-1)^7+1 := by
  intro hd
  let R := 35*n^6+7*n^5-21*n^4-21*n^3+7*n^2+35*n+1
  have hR : n^7+1 ∣ R := by
    have h := dvd_sub hd (dvd_mul_right (n^7+1) (n^7-1-7*n^5+21*n^3-35*n))
    have hid : (n^2-1)^7+1 - (n^7+1)*(n^7-1-7*n^5+21*n^3-35*n) = R := by
      dsimp [R]
      ring
    rw [hid] at h
    exact h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := power_chain (by omega : 1 ≤ n)
  have hscale := mul_nonneg (show 0 ≤ n-100 by omega) (show 0 ≤ n^6 by positivity)
  have hsmall := mul_nonneg (show 0 ≤ n^2-4 by nlinarith) (show 0 ≤ n^4 by positivity)
  have hpos : 0 < R := by dsimp [R]; nlinarith
  have hbound : R < n^7+1 := by dsimp [R]; nlinarith
  have := Int.le_of_dvd hpos hR
  omega

lemma square_offsets_small : ∀ n : Fin 100, 1 < n.val →
    ¬ (n.val:ℤ)^7+1 ∣ ((n.val:ℤ)^2+1)^7+1 ∧
    ¬ (n.val:ℤ)^7+1 ∣ ((n.val:ℤ)^2-1)^7+1 := by decide +kernel

lemma square_offsets {n : ℕ} (hn : 1 < n) :
    ¬ (n:ℤ)^7+1 ∣ ((n:ℤ)^2+1)^7+1 ∧
    ¬ (n:ℤ)^7+1 ∣ ((n:ℤ)^2-1)^7+1 := by
  by_cases h : n < 100
  · exact square_offsets_small ⟨n,h⟩ hn
  · exact ⟨square_plus_large (by omega),square_minus_large (by omega)⟩

end A066023Investigation
#print axioms A066023Investigation.square_offsets
