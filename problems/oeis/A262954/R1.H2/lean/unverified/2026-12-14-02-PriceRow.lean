import DetRow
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
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}

def gram (n D : ℕ) (z₁ z₂ : Index) := ‖atom n D 0 1 z₁‖ * ‖atom n D 0 1 z₂‖

theorem gram_nn (n D : ℕ) (z₁ z₂ : Index) : 0≤gram n D z₁ z₂ := by unfold gram; positivity

theorem front_price (hs : shallow n D) (ht : TauCap n D u) (h : z₁∈fronts D W t) :
    ‖atom n D 0 1 z₁‖ ≤ (logPrice n D*u^3)*(1/(z₁.1:ℝ)) := by
  have hq := (mem_fronts.mp h).1
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast q_front h),mul_comm]
  exact (atom_log hs hq (b_front h)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (tau_pos _) (ht.small (odd_mem.mp hq).2.1) 3) (logPrice_nn ..))

theorem row_price (hs : shallow n D) (ht : TauCap n D u) (h : z₁∈fronts D W t) (h₀ : ℤ) :
    ∑ z∈followers D W t z₁ h₀,‖atom n D 0 1 z‖ ≤
      (logPrice n D*u^4*har D)*(1/(z₁.1:ℝ)) := by
  have hh := har_nn D
  have hl := logPrice_nn n D
  have hu := ht.nn
  apply (sum_le_sum fun z hz => front_price hs ht (mem_filter.mp hz).1).trans
  rw [← mul_sum]
  have h₁ := (row_har h h₀).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ht.small (odd_mem.mp (mem_fronts.mp h).1).2.1) hh)
    (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0≤logPrice n D*u^3)).trans
  exact le_of_eq (by ring)

theorem slice_size (hw : 0<W) (q : ℕ) (t : ℝ) :
    (W:ℝ)*(slice q W t).card ≤ 4*q := by
  have h : slice q W t ⊆ band q W :=
    fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2
  rw [mul_comm]
  exact_mod_cast (Nat.mul_le_mul_right _ (card_le_card h)).trans (band_size hw q)

theorem fronts_har (hw : 0<W) (D : ℕ) (t : ℝ) :
    (∑ z∈fronts D W t, (1/(z.1:ℝ))*(1/(z.1:ℝ))) ≤ 4*har D / W := by
  rw [fronts,sum_sigma,le_div_iff₀ (by positivity),sum_mul,Mesh.har_eq,mul_sum]
  have hi : roughSet 2 D ⊆ Icc 1 D :=
    fun q hq => mem_Icc.mpr ⟨(odd_mem.mp hq).1,(odd_mem.mp hq).2.1⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (4:ℝ)*(1/q)) hi
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro q hq
  have hp := (odd_mem.mp hq).1
  simp only [sum_const,nsmul_eq_mul]
  have hh := slice_size hw q t
  apply le_trans _ (show 4*(q:ℝ)*(1/q*(1/q)) = 4*(1/q) by field_simp).le
  exact le_trans (by rw [mul_comm _ (W:ℝ),← mul_assoc])
    (mul_le_mul_of_nonneg_right hh (by positivity))

end
end A262954.Window

