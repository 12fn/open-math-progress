import CostCommon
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

variable {G : ℕ}

def commonFee (n D k : ℕ) (u : ℝ) := 16*logPrice n D*har D*u^7*(k+3)

theorem har_nn (D : ℕ) : 0 ≤ har D := by
  rw [Mesh.har_eq]; exact sum_nonneg fun _ _ => by positivity

theorem commonFee_nn (ht : TauCap n D u) (k : ℕ) : 0≤commonFee n D k u := by
  have := ht.nn
  have := har_nn D
  have := logPrice_nn n D
  unfold commonFee; positivity

theorem group_sum_common (ht : TauCap n D u) (hs : shallow n D)
    (hk : D<2^k*W) (hG : 0<G) (hw : G≤W) (hg : G≤g) (t : ℝ) :
    (∑ q∈roughSet 2 D with g∣q, ‖groupB n D W t q‖) ≤ commonFee n D k u / G := by
  have h₀ := hG.trans_le hw
  have h₁ := hG.trans_le hg
  have hu := ht.nn
  have hp := logPrice_nn n D
  have hh := har_nn D
  by_cases h : ∀ q ∈ (roughSet 2 D).filter (fun q => g∣q), groupB n D W t q = 0
  · rw [sum_eq_zero (fun q hq => norm_eq_zero.mpr (h q hq))]
    exact div_nonneg (commonFee_nn ht _) (Nat.cast_nonneg _)
  push Not at h
  obtain ⟨q,hq,hv⟩ := h
  obtain ⟨hr,hd⟩ := mem_filter.mp hq
  obtain ⟨ha,hl,ho⟩ := odd_mem.mp hr
  have he := common_blockCost h₀ ht hs hk ((Nat.le_of_dvd ha hd).trans hl)
    (odd_dvd ho hd) (sqdiv (group_active hs hr hv) hd)
  have hsub : (roughSet 2 D).filter (fun q => g∣q) ⊆ dset D g := by
    intro p h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_dset.mpr ⟨(odd_mem.mp h).1,(odd_mem.mp h).2.1,h'⟩
  have hsum := (sum_le_sum_of_subset_of_nonneg (f:=blockCost n W) hsub
    (fun _ _ _ => blockCost_nn ..)).trans he
  apply le_trans (b:=logPrice n D * u^3 * ∑ p∈roughSet 2 D with g∣p,blockCost n W p)
  · rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    have hm := (mem_filter.mp h).1
    exact (group_cost hs h₀ hm t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_pos p)
        (ht.small (odd_mem.mp hm).2.1) _) hp) (blockCost_nn ..))
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ)≤logPrice n D*u^3)).trans
  have hfrac : 2/(W:ℝ)+((k:ℝ)+1)/g ≤ 2/(G:ℝ)+((k:ℝ)+1)/G := by gcongr
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac (by positivity))
    (by positivity)).trans
  exact le_of_eq (by unfold commonFee;ring)

theorem group_sum_all (ht : TauCap n D u) (hs : shallow n D)
    (hk : D<2^k*W) (hw : 0<W) (t : ℝ) :
    (∑ q∈roughSet 2 D, ‖groupB n D W t q‖) ≤ commonFee n D k u := by
  simpa using group_sum_common ht hs hk (G:=1) (g:=1) (by decide) hw le_rfl t

end
end A262954.Window

