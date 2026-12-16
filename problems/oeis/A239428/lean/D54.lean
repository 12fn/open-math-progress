import D53
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def constant : ℝ := 60*(12*(44/base 8)^4)^4

theorem constant_pos : 0 < constant := by
  have := base_pos 8
  unfold constant
  positivity

theorem scale_cap (hk : 8 ≤ K) (hl : 1 ≤ log K) :
    60*(scale K)^4 ≤ constant*(log K)^16 := by
  have h₁ := base_pos K
  have h₂ := base_pos 8
  have h₃ : 0 < log K := by linarith
  have hb : 1/base K ≤ 44/base 8*log K := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ h₁ h₂]
    linarith only [Triple.base_lower hk,mul_le_mul_of_nonneg_right hl h₁.le]
  calc
    _ = 60*(12*(1/base K)^4)^4 := by rw [div_pow,one_pow];unfold scale;ring
    _ ≤ 60*(12*(44/base 8*log K)^4)^4 := by gcongr
    _ = _ := by unfold constant;ring

theorem large_index {ε : ℝ} (he : 0 < ε) (H : ℕ) :
    ∃ d : ℕ, H+1 ≤ d ∧ 60*(scale (96*d))^4 < d*ε^2 := by
  have hc := constant_pos
  have ht := (Short.log_power 16).eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < ε^2/(96*constant)))
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))
  obtain ⟨D,hD⟩ := eventually_atTop.mp (ht.and hl)
  let d := D+H+1
  have hd : H+1 ≤ d := by unfold d;omega
  obtain ⟨h₁,h₂⟩ := hD (96*d) (by unfold d;omega)
  refine ⟨d,hd,lt_of_le_of_lt (scale_cap (by omega) h₂) ?_⟩
  have h₃ : 0 < d := by omega
  have h := (div_lt_div_iff₀ (by positivity : (0:ℝ) < ↑(96*d:ℕ))
    (by positivity : (0:ℝ) < 96*constant)).mp h₁
  rw [Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  linarith only [h]

theorem beats_factorial {ε : ℝ} (he : 0 < ε) (H : ℕ) :
    ∃ s K : ℕ, 0 < s ∧ H+8 ≤ K ∧ 24*(2*s) ≤ K ∧
      60*(scale K)^(2*s) < s.factorial*ε^s := by
  obtain ⟨d,hd,h⟩ := large_index he H
  have ht : d^d ≤ (2*d).factorial :=
    calc
      d^d ≤ (d+1)^d := Nat.pow_le_pow_left (by omega) _
      _ ≤ d.factorial * (d+1)^d := Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)
      _ ≤ _ := by rw [two_mul];exact Nat.factorial_mul_pow_le_factorial
  refine ⟨2*d,96*d,by omega,by omega,by omega,?_⟩
  have hs := scale_pos (96*d)
  calc
    _ ≤ (60*scale (96*d)^4)^d := by
      rw [mul_pow,← pow_mul,show 2*(2*d)=4*d by omega]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    _ < ((d:ℝ)*ε^2)^d := by gcongr;omega
    _ ≤ _ := by
      rw [mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

end

end A239428.Spectrum
