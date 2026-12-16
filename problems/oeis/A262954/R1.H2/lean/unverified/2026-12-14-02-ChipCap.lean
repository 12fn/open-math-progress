import ChipArc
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

theorem chip_cap (hq : 0<q) (hw : 0<W) (t : ℝ) (x : ℕ) :
    ‖chipAll W t x q‖ ≤ q*kernelCap W q 0 x := by
  have h₁ : ‖chipAll W t x q‖ ≤ q*(4/(W:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (q:ℝ)]
    apply le_trans _ (show ((band q W).card:ℝ)*W ≤ 4*q by exact_mod_cast band_size hw q)
    rw [chip_expand]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (norm_sum_le _ _).trans
    simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_card
      (show selectBand q W t ⊆ band q W from filter_subset ..))
  unfold kernelCap
  split
  · exact h₁
  next h =>
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    refine le_min h₁ ?_
    have : 0<(dist q 0 x:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [← mul_div_assoc,le_div_iff₀ this,mul_comm (q:ℝ)]
    exact chip_cap_dist hq hw t x

theorem chip_mod (hq : 0<q) (W x : ℕ) (t : ℝ) :
    chipAll W t x q = chipAll W t (x%q) q := by
  have hx : x%q ≡ x [MOD q] := Nat.mod_mod ..
  unfold chipAll chip
  refine sum_congr rfl fun b _ => ?_
  rw [psi_eq hq (hx.mul_left b)]

def nearCost (n W q : ℕ) := ∑ x ∈ blocked n q, kernelCap W q 0 x

theorem nearCost_nn (n W q : ℕ) : 0≤nearCost n W q := sum_nonneg fun _ _ => cap_nn ..

theorem chip_all_cost (he : e∣q) (hq : 0<q) (hw : 0<W) (hx : x ∈ blocked n q) (t : ℝ) :
    ‖chipAll W t x e‖ ≤ e*nearCost n W e := by
  have h := Nat.pos_of_dvd_of_pos he hq
  rw [chip_mod h]
  exact (chip_cap h hw t _).trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun a => kernelCap W e 0 a) (fun _ _ => cap_nn ..)
      (reduce_root he h hx)) (Nat.cast_nonneg _))

def blockCost (n W q : ℕ) :=
    ∑ p ∈ q.divisorsAntidiagonal, nearCost n W p.2 / p.1

theorem blockCost_nn (n W q : ℕ) : 0≤blockCost n W q :=
  sum_nonneg fun _ _ => div_nonneg (nearCost_nn ..) (Nat.cast_nonneg _)

theorem chip_red_cost (hq : 0<q) (hw : 0<W) (hx : x ∈ blocked n q) (t : ℝ) :
    ‖chipRed W t x q‖ ≤ q*blockCost n W q := by
  apply (chip_mobius hq W t x).trans
  unfold blockCost
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h₁ := (Nat.mem_divisorsAntidiagonal.mp hp).1
  have h₂ : p.2∣q := by rw [← h₁];exact dvd_mul_left ..
  apply (chip_all_cost h₂ hq hw hx t).trans
  have h₃ : 0<p.1 := Nat.pos_of_dvd_of_pos (h₁ ▸ dvd_mul_right p.1 p.2) hq
  rw [← h₁,Nat.cast_mul]
  exact le_of_eq (by field_simp)

end
end A262954.Window

