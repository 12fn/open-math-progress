import R6as
open OMA.S_oeis_a262954
namespace A262954
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd)
variable {T U : Finset ℕ} {l₁ l₂ : ℝ}

theorem mixed_gain (hl : 2 ≤ L) (K : ℕ) :
    gain K L ≤ Joint.price K L/2*(Joint.price K L/4/4) := by
  have hp := Joint.price_pos K L
  have h₁ : Joint.price K L/4^L ≤ Joint.price K L/16 :=
    div_le_div_of_nonneg_left hp.le (by norm_num)
      ((by norm_num : (16:ℝ) ≤ 4^2).trans (pow_le_pow_right₀ (by norm_num) hl))
  have h₂ := h₁.trans (by linarith only [Joint.price_le K L] : Joint.price K L/16 ≤ 1)
  apply (pow_le_pow_of_le_one (by positivity) h₂ hl).trans
  apply (pow_le_pow_left₀ (by positivity) h₁ 2).trans
  nlinarith [sq_nonneg (Joint.price K L)]

theorem mixed (hk : 0 < K) (hf : Fine K Z) (hx : 0 < X) (hy : X ≤ Z^K)
    (hl : 2 ≤ L) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : Valid Z X a) (hb : B ⊆ ps Z X) (hs : inCell B t v)
    (hb' : T ⊆ ps Z X) (hs' : inCell T u v)
    (hm : Joint.price K L ≤ ∑ p ∈ B, Joint.excess a p)
    (hm' : Joint.price K L ≤ ∑ p ∈ T, Joint.excess a p)
    (hz : 24*4^L ≤ Joint.price K L * Z)
    (hg : t+u+2*v ≤ Real.log X) (hg' : Real.log X ≤ t+u+Real.log Z) :
    gain K L ≤ part (ps Z X) a (Real.log X) := by
  have hz₀ := Nat.zero_lt_of_lt hf.1
  have hp := Joint.price_pos K L
  have h₀ : 24*4^2 ≤ Joint.price K L * Z :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl) (by norm_num)) hz
  have h₁ (p : ℕ) (h : p ∈ B) (E : Finset ℕ) :
      Joint.price K L/4/4 ≤
        part ((ps Z X).erase p) (trim a E) (Real.log X-Real.log p) := by
    have h₃ : Joint.price K L/4 ≤ ∑ q ∈ T.erase p,
        Joint.excess (fun q => if q=p then 0 else trim a E q) q := by
      by_cases ht : p ∈ T
      · exact step_mass hz₀ ha hb' ht hm' (by linarith only [h₀]) E
      rw [erase_eq_of_notMem ht,sum_congr rfl (show ∀ q ∈ T,
        Joint.excess (fun q => if q=p then 0 else trim a E q) q = Joint.excess (trim a E) q by
          intro q hq
          simp [Joint.excess,show q ≠ p by rintro rfl;contradiction])]
      exact le_trans (by linarith only [hm',hp]) (trim_mass ha hb' E)
    have h₄ := hs p h
    rw [erase_part (hb h)]
    have h₅ := boost (k:=1) (u:=Real.log X-Real.log p) hk hf hx hy hu (le_add_of_nonneg_right hv)
      (zero_valid (trim_valid ha E) p) ((erase_subset ..).trans hb')
      (fun q hq => hs' q (mem_of_mem_erase hq)) (by positivity) h₃
      (by norm_num;linarith only [h₀]) (by push_cast;linarith) (by push_cast;linarith)
      (by linarith)
    simpa using h₅
  have h₂ := restore ha hb h₁
  exact (mixed_gain hl K).trans ((mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans
    (h₂.trans (sub_le_self _ (partial_nn hk hf hx hy (trim_valid ha B)
      (Real.log_nonneg (by exact_mod_cast hx)) le_rfl))))

end
end Tight

end A262954
