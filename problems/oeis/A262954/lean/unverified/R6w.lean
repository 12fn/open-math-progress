import R6v
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}

theorem boost (hk : 0 < K) (hf : MainWeight.Fine K Z) (hx : 0 < X) (hy : X ≤ Z^K)
    (ht : 0 ≤ t) (hw : t ≤ v)
    (ha : Valid Z X a) (hb : B ⊆ ps Z X) (hs : ∀ p ∈ B, t ≤ Real.log p ∧ Real.log p ≤ v)
    (hh : 0 < h) (hm : h ≤ ∑ p ∈ B, excess a p) (hz : 24*4^k ≤ h*Z)
    (hu : k*v ≤ u) (hl : u ≤ k*t + Real.log Z) (hu' : u ≤ Real.log X) :
    (h/4^k)^k ≤ part (ps Z X) a u := by
  have hz' : 0 < Z := Nat.zero_lt_of_lt hf.1
  induction k generalizing a B h u with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add] at hu hl
    rw [part_start hz' a hu hl,pow_zero]
  | succ k ih =>
    have hn : 0 ≤ u := le_trans (mul_nonneg (by positivity) (ht.trans hw)) hu
    have hn' := partial_nn hk hf hx hy (trim_valid ha B) hn hu'
    have h₀ : 24 ≤ h*Z := le_trans (le_mul_of_one_le_right (by norm_num)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))) hz
    have hl' (p) (hp : p ∈ B) (S : Finset ℕ) :
        (h/4/4^k)^k ≤ part ((ps Z X).erase p) (trim a S) (u-Real.log p) := by
      rw [erase_part (hb hp)]
      obtain ⟨h₁,h₂⟩ := hs p hp
      rw [Nat.cast_succ,add_mul] at hu hl
      rw [pow_succ] at hz
      exact ih (zero_valid (trim_valid ha S) p) ((erase_subset ..).trans hb)
        (fun q hq => hs q (mem_of_mem_erase hq)) (by positivity)
        (step_mass hz' ha hb hp hm h₀ S) (by linarith only [hz])
        (by linarith) (by linarith) (by linarith)
    have h₁ := restore ha hb hl'
    have h₂ : h/4^(k+1) ≤ (∑ p ∈ B, excess a p)/2 := by
      have hv : (2:ℝ) ≤ 4^(k+1) :=
        (by norm_num : (2:ℝ) ≤ 4).trans (le_self_pow₀ (by norm_num) (by omega))
      exact (div_le_div_of_nonneg_left hh.le (by norm_num) hv).trans (by linarith)
    rw [show h/4/4^k = h/4^(k+1) by rw [pow_succ']; field_simp] at h₁
    rw [pow_succ' (_/_) k]
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans
      (h₁.trans (sub_le_self _ hn'))

end
end Joint

end A262954
