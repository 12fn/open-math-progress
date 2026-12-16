import DetPrice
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
variable {z z' : Index × Index}

def crossTerm (n D : ℕ) (z : Index × Index) :=
    (atom n D 0 1 z.1 * conj (atom n D 0 1 z.2)).re

def overlap (z : Index × Index) := z.1.1.gcd z.2.1
def largeMod (z : Index × Index) := z.1.1.lcm z.2.1
def signedDet (z : Index × Index) := detAt z.1 z.2

def alive (n : ℕ) (z : Index × Index) :=
    rootAmp n z.1.1 z.1.2 ≠ 0 ∧ rootAmp n z.2.1 z.2.2 ≠ 0

def frame (n D W G : ℕ) (t : ℝ) := (frontPairs D W t).filter fun z =>
    overlap z<G ∧ alive n z

theorem frame_mem : z∈frame n D W G t ↔
    (z.1∈fronts D W t ∧ z.2∈fronts D W t) ∧ overlap z<G ∧ alive n z := by
  rw [frame,frontPairs,mem_filter,mem_product]

theorem cross_price (n D : ℕ) (z : Index × Index) : |crossTerm n D z| ≤ weightOf n D z := by
  apply (Complex.abs_re_le_norm _).trans_eq
  rw [_root_.norm_mul,RCLike.norm_conj]
  rfl

theorem small_expand (n D W G : ℕ) (t : ℝ) :
    smallCorr n D W G t =
    ∑ z∈frontPairs D W t with overlap z<G, crossTerm n D z := by
  rw [frontPairs,sum_filter,sum_product,fronts,sum_sigma,smallCorr]
  refine sum_congr rfl fun q _ => ?_
  simp only [sum_sigma]
  conv_rhs => rw [sum_comm]
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [overlap]
  split
  · rename_i h
    simp only [h,if_true,pairRe,groupB,map_sum,sum_mul_sum,Complex.re_sum,crossTerm]
  next h => simp [h]

theorem frame_eq (n D W G : ℕ) (t : ℝ) :
    smallCorr n D W G t = ∑ z∈frame n D W G t, crossTerm n D z := by
  rw [small_expand,frame,← filter_filter]
  symm
  apply sum_subset (filter_subset ..)
  intro z hz h
  have hh : ¬alive n z := fun ha => h (mem_filter.mpr ⟨hz,ha⟩)
  unfold alive at hh
  by_cases he : rootAmp n z.1.1 z.1.2 = 0
  · simp [crossTerm,atom,he]
  have hf : rootAmp n z.2.1 z.2.2 = 0 := by_contra fun hn => hh ⟨he,hn⟩
  simp [crossTerm,atom,hf]

end
end A262954.Window

