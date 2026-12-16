import WeightedCyl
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
theorem atom_log (hw : shallow n D) (hq : q ∈ roughSet 2 D) (hb : b∈red q) :
    q*‖atom n D 0 1 ⟨q,b⟩‖ ≤ logPrice n D * LogBound.tau q^3 := by
  obtain ⟨hp,hl,_⟩ := odd_mem.mp hq
  simp only [atom,_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases ha : rootAmp n q b=0
  · rw [ha,norm_zero,mul_zero,mul_zero]
    exact mul_nonneg (logPrice_nn _ _) (pow_nonneg (tau_pos _) _)
  have hs := active_squarefree hw hp hl (mem_red.mp hb).2 ha
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
    (rootAmp_le ..)) (Nat.cast_nonneg _)).trans
  exact cyl_log hw hp hs

theorem layer_log (hs : shallow n D) (hw : 0<W) (hq : q∈roughSet 2 D) :
    W*(∑ b ∈ layerSet q W, ‖atom n D 0 1 ⟨q,b⟩‖^2) ≤
      4*(logPrice n D)^2*(LogBound.tau q^6/q) := by
  have h₀ := (odd_mem.mp hq).1
  have h₁ : 0<(q:ℝ) := by exact_mod_cast h₀
  have h₂ : (W:ℝ)*(layerSet q W).card ≤ 4*q := by
    have ht := (Nat.mul_le_mul_right W (card_le_card (show layerSet q W ⊆ band q W
      from fun b h => (mem_filter.mp h).2))).trans (band_size hw q)
    rw [mul_comm]
    exact_mod_cast ht
  apply le_trans (b:=(W:ℝ)*∑ _b ∈ layerSet q W,(logPrice n D*LogBound.tau q^3/q)^2)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine sum_le_sum fun b hb => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [le_div_iff₀ h₁,mul_comm]
    exact atom_log hs hq (mem_filter.mp hb).1
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

def logEnergy (n D : ℕ) := 4*rev (8*n+1)^28 * har D^72

theorem fixed_log (hs : shallow n D) (hw : 0<W) :
    W*(∑ z ∈ tones D W, ‖atom n D 0 1 z‖^2) ≤ logEnergy n D := by
  rw [tones,sum_sigma,mul_sum]
  apply (sum_le_sum fun q hq => layer_log hs hw hq).trans
  rw [← mul_sum]
  have he : (∑ q ∈ roughSet 2 D, LogBound.tau q^6/q) ≤ har D^64 := by
    apply le_trans _ (av_le D 6)
    apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => div_nonneg (by positivity) (Nat.cast_nonneg _))
    exact fun q h => mem_Icc.mpr ⟨(odd_mem.mp h).1,(odd_mem.mp h).2.1⟩
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by rw [logPrice,logEnergy];ring)

theorem subset_log {A : Finset Index} (hs : shallow n D) (hw : 0<W) (ha : A ⊆ tones D W) :
    W*‖∑ z ∈ A, atom n D 0 1 z‖^2 ≤ (A.card:ℝ)*logEnergy n D := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun z => ‖atom n D 0 1 z‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le A (atom n D 0 1)) 2).trans h) (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _))
    (Nat.cast_nonneg _)).trans (fixed_log hs hw)

theorem survives_log {A : Finset Index} (hs : shallow n D) (hw : 0<W) (hu : 0≤u)
    (ha : (A.card:ℝ)*logEnergy n D ≤ W*u^2)
    (ht : 2*u < ‖sweep n D W 0 1 t‖) :
    u < ‖∑ z ∈ ({z ∈ tones D W | freq z ≤ t} \ A),atom n D 0 1 z‖ := by
  let S := {z ∈ tones D W | freq z ≤ t}
  have he := subset_log hs hw (show S ∩ A ⊆ tones D W from
    inter_subset_left.trans (filter_subset ..))
  have hl : 0≤logEnergy n D := by unfold logEnergy;positivity
  have hv := he.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) hl).trans ha)
  have hh : ‖∑ z ∈ S ∩ A, atom n D 0 1 z‖ ≤ u :=
    (sq_le_sq₀ (norm_nonneg _) hu).mp
      (le_of_mul_le_mul_left hv (show (0:ℝ)<W by positivity))
  change 2*u < ‖∑ z ∈ S, atom n D 0 1 z‖ at ht
  have heq : S \ (S ∩ A) = S \ A := by ext z;simp
  rw [← sum_sdiff (show S ∩ A ⊆ S from inter_subset_left),heq] at ht
  change u < ‖∑ z ∈ S \ A,atom n D 0 1 z‖
  linarith only [hh,ht.trans_le (norm_add_le ..)]

end
end A262954.Window
