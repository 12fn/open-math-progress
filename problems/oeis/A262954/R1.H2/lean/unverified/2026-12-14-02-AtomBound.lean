import CylCost
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem rootAmp_le (n q b : ℕ) : ‖rootAmp n q b‖ ≤ 1 := by
  rw [rootAmp,rootAvg,norm_div,Complex.norm_natCast]
  have he : ‖∑ x ∈ blocked n q, conj (psi q (b*x))‖ ≤ ((blocked n q).card:ℝ) := by
    apply (norm_sum_le ..).trans
    simp [psi,Wave.e_norm]
  exact div_le_one_of_le₀ he (Nat.cast_nonneg _)

def ampPrice (n D : ℕ) := LogBound.tau (8*n+1)*har D ^4

theorem ampPrice_nn (n D : ℕ) : 0≤ampPrice n D :=
  mul_nonneg (tau_pos _) (by positivity)

theorem atom_bound (hw : shallow n D) (hq : q ∈ roughSet 2 D) (hb : b∈red q) :
    q*‖atom n D 0 1 ⟨q,b⟩‖ ≤ ampPrice n D * LogBound.tau q^2 := by
  obtain ⟨hp,hl,_⟩ := odd_mem.mp hq
  simp only [atom,_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases ha : rootAmp n q b=0
  · rw [ha,norm_zero,mul_zero,mul_zero]
    exact mul_nonneg (ampPrice_nn _ _) (sq_nonneg _)
  have hs := active_squarefree hw hp hl (mem_red.mp hb).2 ha
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
    (rootAmp_le ..)) (Nat.cast_nonneg _)).trans
  apply (cyl_cost hw hp hs).trans
  rw [ampPrice,mul_right_comm (LogBound.tau (8*n+1))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (av_le D 2) (tau_pos _)) (sq_nonneg _)

def layerSet (q W : ℕ) := (red q).filter fun b => b∈band q W
theorem layer_energy (hs : shallow n D) (hw : 0<W) (hq : q∈roughSet 2 D) :
    W*(∑ b ∈ layerSet q W, ‖atom n D 0 1 ⟨q,b⟩‖^2) ≤
      4*(ampPrice n D)^2*(LogBound.tau q^4/q) := by
  have h₀ := (odd_mem.mp hq).1
  have h₁ : 0<(q:ℝ) := by exact_mod_cast h₀
  have h₂ : (W:ℝ)*(layerSet q W).card ≤ 4*q := by
    have ht := (Nat.mul_le_mul_right W (card_le_card (show layerSet q W ⊆ band q W
      from fun b h => (mem_filter.mp h).2))).trans (band_size hw q)
    rw [mul_comm]
    exact_mod_cast ht
  apply le_trans (b:=(W:ℝ)*∑ _b ∈ layerSet q W,(ampPrice n D*LogBound.tau q^2/q)^2)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine sum_le_sum fun b hb => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [le_div_iff₀ h₁,mul_comm]
    exact atom_bound hs hq (mem_filter.mp hb).1
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

end
end A262954.Window
