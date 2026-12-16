import CommonGroup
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

theorem row_mass (ht : TauCap n D u) (hs : shallow n D)
    (hk : D<2^k*W) (hG : 0<G) (hw : G≤W) (hq : q∈roughSet 2 D) (t : ℝ) :
    (∑ p∈roughSet 2 D with G≤q.gcd p, ‖groupB n D W t p‖) ≤
    u*(commonFee n D k u / G) := by
  let A := q.divisors.filter fun g => G≤g
  let f (p) := ‖groupB n D W t p‖
  have hh (p) (_ : p∈roughSet 2 D) (hv : G≤q.gcd p) :
      f p ≤ ∑ g∈A, if g∣p then f p else 0 := by
    have hd : q.gcd p∈A := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.gcd_dvd_left ..,(odd_mem.mp hq).1.ne'⟩,hv⟩
    apply le_trans _ (single_le_sum (f:=fun g => if g∣p then f p else 0)
      (fun g _ => by unfold f;split <;> positivity) hd)
    rw [if_pos (Nat.gcd_dvd_right ..)]
  apply le_trans (b:=∑ p∈roughSet 2 D, ∑ g∈A, if g∣p then f p else 0)
  · rw [sum_filter]
    apply sum_le_sum
    intro p hp
    split
    · exact hh p hp ‹_›
    exact sum_nonneg fun g _ => by unfold f;split <;> positivity
  rw [sum_comm]
  apply le_trans (b:=∑ _g∈A,commonFee n D k u / G)
  · refine sum_le_sum fun g hg => ?_
    rw [← sum_filter]
    exact group_sum_common ht hs hk hG hw (mem_filter.mp hg).2 t
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (commonFee_nn ht _) (Nat.cast_nonneg _))
  exact (Nat.cast_le.mpr (card_le_card (show A ⊆ q.divisors from filter_subset ..))).trans
    (ht.small (odd_mem.mp hq).2.1)

def sharedMass (n D W G : ℕ) (t : ℝ) :=
    ∑ q∈roughSet 2 D, ∑ p∈roughSet 2 D with G≤q.gcd p,
      ‖groupB n D W t q‖ * ‖groupB n D W t p‖

theorem shared_mass (ht : TauCap n D u) (hs : shallow n D)
    (hk : D<2^k*W) (hG : 0<G) (hw : G≤W) (t : ℝ) :
    sharedMass n D W G t ≤ u*commonFee n D k u^2 / G := by
  have hh := commonFee_nn ht k
  have hu := ht.nn
  apply le_trans (b:= (∑ q∈roughSet 2 D, ‖groupB n D W t q‖) * (u*(commonFee n D k u / G)))
  · rw [sharedMass,sum_mul]
    apply sum_le_sum
    intro q hq
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (row_mass ht hs hk hG hw hq t) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_right (group_sum_all ht hs hk (hG.trans_le hw) t)
    (by positivity : 0≤u*(commonFee n D k u/G))).trans
  exact le_of_eq (by ring)

end
end A262954.Window

