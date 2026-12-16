import DExtent
open Real OMA.S_oeis_a259899
namespace HeightSwitch.Uniform
noncomputable section
open Chords

lemma near_height {s : ℝ} {L J i j : ℕ} (hi : Dual.Close s i L)
    (hj : 0 < (J:ℝ)^2-s*j-shiftQ s)
    (hij : (J:ℝ)^2-s*j-shiftQ s ≤ (L:ℝ)^2-s*i-shiftQ s)
    (hu : L < J) (hb : J ≤ L+Dual.D)
    (hr : (L:ℝ)^2*((L:ℝ)^2-s*i-shiftQ s) ≤ 0.29) : Dual.Close s j J := by
  have h₁ : (L:ℝ) < J := by exact_mod_cast hu
  have h₂ : (J:ℝ) ≤ (L:ℝ)+Dual.D := by exact_mod_cast hb
  have h₃ : (J:ℝ) ≤ 1.01*L := by linarith only [h₂,hi.1,Dual.largeH,Dual.dpos]
  have h₄ : (J:ℝ)^2 ≤ 1.1*(L:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) J) h₃ 2,sq_nonneg (L:ℝ)]
  exact ⟨hi.1.trans h₁.le,hj,by linarith only [mul_le_mul h₄ hij hj.le (by positivity),hr]⟩

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma distant {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    modalHeight i + Dual.D ≤ modalHeight j := by
  obtain ⟨hv,hp⟩ := violated hk hm hi hj h
  have h₁ := Dual.close_of_bad hk hm hv
  have h₂ := directed hk hm hi hj h
  have h₃ := mode_mono i j hi (by omega)
  have h₄ : downR (K^2) i = (↑(modalHeight i+1:ℕ):ℝ)^2-K^2*i-shiftQ (K^2) := by
    unfold downR Gaps.R Gaps.A; push_cast; rfl
  have h₅ : up (K^2) j = (↑(modalHeight j+2:ℕ):ℝ)^2-K^2*j-shiftQ (K^2) := by
    rw [up_eq,high_cast]; push_cast; rfl
  have ht := Envelope.upper_residual hk hm hi
  have hf : ((i:ℝ)+3)*downR (K^2) i < 0.105 := ht.trans_lt Envelope.slope_bounds.2.2.1
  have hu : (↑(modalHeight i+1:ℕ):ℝ)^2 ≤ 11/4*((i:ℝ)+3) := by
    have hq : 0 < downR (K^2) i := hp.trans_le h
    linarith only [h₄,hf,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hq.le,
      mul_le_mul_of_nonneg_right (scale_refined hk hm).2 (Nat.cast_nonneg (α := ℝ) i),
      (shift_range hk hm).2]
  have hr : (↑(modalHeight i+1:ℕ):ℝ)^2*downR (K^2) i ≤ 0.29 := by
    linarith only [mul_le_mul_of_nonneg_right hu (hp.trans_le h).le,hf]
  rw [h₄] at h hr
  rw [h₅] at hp h
  by_contra! he
  have h' := near_height h₁ hp h (by omega) (by omega) hr
  have hh := Dual.spacing hk hm h₁ h' (by omega)
  omega

lemma onset {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    RowGap.T < i := by
  have hv := (violated hk hm hi hj h).1
  by_contra! hu
  exact hv.2 ((Local.pass_iff hi _).mpr (Wide.Lattice.certified_4096 hk hm i hi hu).2)

end
end HeightSwitch.Uniform
