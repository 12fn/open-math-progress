import ChipCap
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

def slice (q W : ℕ) (t : ℝ) := (layerSet q W).filter fun b => freq ⟨q,b⟩≤t

def groupB (n D W : ℕ) (t : ℝ) (q : ℕ) := ∑ b ∈ slice q W t, atom n D 0 1 ⟨q,b⟩

theorem sweep_group (n D W : ℕ) (t : ℝ) :
    sweep n D W 0 1 t = ∑ q ∈ roughSet 2 D, groupB n D W t q := by
  rw [sweep,tones,sum_filter,sum_sigma]
  apply sum_congr rfl
  intro q _
  simp only [groupB,slice,layerSet,sum_filter]

theorem chip_red_eq (q W x : ℕ) (t : ℝ) :
    chipRed W t x q = ∑ b ∈ slice q W t, conj (psi q (b*x)) := by
  unfold chipRed chip slice layerSet
  rw [← sum_filter,filter_filter]

theorem group_avg (n D W q : ℕ) (t : ℝ) :
    groupB n D W t q = (cyl n D q 0 1:ℂ) * rootAvg n q (fun x => chipRed W t x q) := by
  simp only [groupB,atom,rootAmp,rootAvg,chip_red_eq]
  rw [← mul_sum,← sum_div,sum_comm]

theorem chip_avg_cost (hq : 0<q) (hw : 0<W) (n : ℕ) (t : ℝ) :
    ‖rootAvg n q (fun x => chipRed W t x q)‖ ≤ q*blockCost n W q := by
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (blockCost_nn n W q)
  rcases (blocked n q).eq_empty_or_nonempty with he|he
  · simpa [rootAvg,he] using h
  rw [rootAvg,norm_div,Complex.norm_natCast,div_le_iff₀
    (show 0<((blocked n q).card:ℝ) by exact_mod_cast card_pos.mpr he)]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun x hx => chip_red_cost hq hw hx t)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem group_active (hs : shallow n D) (hq : q∈roughSet 2 D)
    (hh : groupB n D W t q ≠ 0) :
    Squarefree (q.gcd (8*n+1)) := by
  obtain ⟨b,hb,hv⟩ := exists_ne_zero_of_sum_ne_zero hh
  have hu : rootAmp n q b ≠ 0 := fun h => hv (by simp [atom,h])
  exact active_squarefree hs (odd_mem.mp hq).1 (odd_mem.mp hq).2.1
    (mem_red.mp (mem_filter.mp (mem_filter.mp hb).1).1).2 hu

theorem group_cost (hs : shallow n D) (hw : 0<W) (hq : q∈roughSet 2 D) (t : ℝ) :
    ‖groupB n D W t q‖ ≤ logPrice n D * LogBound.tau q^3 * blockCost n W q := by
  have hp := (odd_mem.mp hq).1
  by_cases h : groupB n D W t q = 0
  · rw [h,norm_zero]
    exact mul_nonneg (mul_nonneg (logPrice_nn ..) (pow_nonneg (tau_pos _) _)) (blockCost_nn ..)
  have ha := group_active hs hq h
  rw [group_avg,_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (chip_avg_cost hp hw n t) (abs_nonneg _)).trans
  rw [← mul_assoc,mul_comm _ (q:ℝ)]
  exact mul_le_mul_of_nonneg_right (cyl_log hs hp ha) (blockCost_nn ..)

end
end A262954.Window

