import Change
namespace HeightSwitch.Endpoints
open Real Bounds Records OMA.S_oeis_a259899
noncomputable section
variable {K : ℝ} {m h i j k : ℕ}

lemma class_eq (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hp : Required (K^2) m h) :
    (m:ℝ)*remainder (K^2) h =
      X h * deviationAt (1/K^2) m + ((classValue (K^2) m : ℝ) - m*(shiftQ (K^2)/K^2)) := by
  have hh := hp.1
  have hb := (before_boundary hk hm (by omega : 100 < h)).2
  have ht := (grid_facts hk hm h (by omega)).2.1
  have hg := hp.2.2
  let Y := (h+2)^2
  have hy : (Y:ℝ) = X h := by simp [Y,X]
  have hr : Y*(1/K^2) - previous (K^2) h - shiftQ (K^2)/K^2 =
      remainder (K^2) h := by
    rw [hy,X,remainder,← hb]
    push_cast
    ring
  have he := hp.2.1.2.1
  rw [mul_comm] at he
  have he' := (le_div_iff₀ (by positivity : (0:ℝ) < 3*(Y:ℝ)+1)).mpr he
  have hi := class_forced (n := previous (K^2) h) (β := shiftQ (K^2)/K^2)
    (by unfold Y; positivity : 0 < Y) hp.2.1.1 he' (hr.symm ▸ ht) (by rw [hr,hy]; exact hg)
  change _ = classValue (K^2) m at hi
  rw [← hi, ← hr, ← hy,deviationAt]
  push_cast
  ring

lemma affine (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m)
    (hi : Required (K^2) m i) (hj : Required (K^2) m j) (hk' : Required (K^2) m k) :
    (X k-X i)*remainder (K^2) j =
      (X k-X j)*remainder (K^2) i + (X j-X i)*remainder (K^2) k := by
  apply mul_left_cancel₀ (by exact_mod_cast hr.1.ne' : (m:ℝ) ≠ 0)
  linear_combination (X k-X i)*class_eq hk hm hj -
    (X k-X j)*class_eq hk hm hi - (X j-X i)*class_eq hk hm hk'

lemma gap_div {s : ℝ} (hr : Record (1/s) m)
    (hi : Required s m i) (hj : Required s m j) (hk' : Required s m k) :
    (m:ℤ) ∣ ((j:ℤ)-i)*(k-j)*((k:ℤ)-i) := by
  have h₁ := (unique_class hr hi.2.1.2.2 hj.2.1.2.2).dvd
  have h₂ := (unique_class hr hj.2.1.2.2 hk'.2.1.2.2).dvd
  push_cast at h₁ h₂
  convert! dvd_sub (dvd_mul_of_dvd_right h₂ ((j:ℤ)-i)) (dvd_mul_of_dvd_right h₁ ((k:ℤ)-j)) using 1
  ring

lemma gap_prod {s : ℝ} (hr : Record (1/s) m) (hm : 10^198 < m)
    (hi : Required s m i) (hj : Required s m j) (hk' : Required s m k)
    (hij : i < j) (hjk : j < k) :
    (10:ℝ)^98 ≤ ((j:ℝ)-i)*(k-j) := by
  have h₁ : (1:ℤ) ≤ (j:ℤ)-i := by omega
  have h₂ : (1:ℤ) ≤ (k:ℤ)-j := by omega
  let d := (j:ℤ)-i
  let e := (k:ℤ)-j
  have hd : 1 ≤ d := h₁
  have he : 1 ≤ e := h₂
  have ht : (m:ℤ) ∣ d*e*(d+e) := by
    rw [show d + e = (k:ℤ)-i by unfold d e; ring]
    exact gap_div hr hi hj hk'
  have hs := Int.le_of_dvd (show 0 < d*e*(d+e) by have : 0 < d := hd; have : 0 < e := he; positivity) ht
  have hm' : (10:ℤ)^198 < m := by exact_mod_cast hm
  have hab : d + e ≤ 2*(d*e) := by nlinarith
  have hp : 0 ≤ d*e := by nlinarith
  have hb : 10^98 ≤ d*e := by
    by_contra! h
    have hu := mul_le_mul_of_nonneg_left hab hp
    nlinarith only [hu,hs,hm',mul_self_le_mul_self hp h.le]
  unfold d e at hb
  exact_mod_cast hb
