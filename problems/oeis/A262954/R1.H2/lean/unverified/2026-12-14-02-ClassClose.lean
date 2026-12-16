import CloseRoots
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

def dset (D g : ℕ) := (Icc 1 D).filter fun d => g∣d

theorem mem_dset : d∈dset D g ↔ 0<d ∧ d≤D ∧ g∣d := by
  rw [dset,mem_filter,mem_Icc,and_assoc]
  rfl

theorem class_bound (hg : 0<g) (n L D : ℕ) :
    ((rootsOn (range (min L D)) n g).card:ℝ) ≤
    2*(1+(L:ℝ)/g)*(blocked n g).card := by
  have h := Moment.class_total hg (show g≤g+L by omega) n
  have hu : rootsOn (range (min L D)) n g ⊆ rootsOn (range (g+L)) n g :=
    filter_subset_filter _ (range_mono (by omega))
  have ha := (Nat.mul_le_mul_left g (card_le_card hu)).trans h
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<g by positivity)
  rw [show (g:ℝ)*(2*(1+(L:ℝ)/g)*(blocked n g).card) =
    2*(g+L:ℝ)*(blocked n g).card by field_simp]
  exact_mod_cast ha

theorem roots_limit (ht : TauCap n D u) (g L : ℕ) :
    (∑ d∈dset D g, ((rootsOn (range (min L D)) n d).card:ℝ)) ≤
    ((rootsOn (range (min L D)) n g).card:ℝ)*u := by
  unfold rootsOn
  simp_rw [← sum_boole]
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro x hx
  have hs : {d ∈ dset D g | 8*x^4 ≡ 8*n+1 [MOD d]} ⊆ (gap n x).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨gap_dvd.mpr (mem_filter.mp hd).2,(gap_pos ..).ne'⟩
  split
  · rw [one_mul,sum_boole]
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (ht.at_gap (by
      have := mem_range.mp hx; omega))
  next h =>
    rw [zero_mul]
    exact le_of_eq (sum_eq_zero fun d hd => if_neg fun he =>
      h (he.of_dvd (mem_dset.mp hd).2.2))

def howClose (n D g L : ℕ) := ∑ d∈dset D g, ((closeRoots n d L).card:ℝ)

theorem howClose_le (ht : TauCap n D u) (hg : 0<g) (L : ℕ) :
    howClose n D g L ≤ 4*u*(blocked n g).card*(1+(L:ℝ)/g) := by
  unfold howClose
  have hm (d) (hd : d∈dset D g) :
      ((closeRoots n d L).card:ℝ) ≤ 2*(rootsOn (range (min L D)) n d).card :=
    by exact_mod_cast close_count (mem_dset.mp hd).1 (mem_dset.mp hd).2.1 n L
  apply (sum_le_sum hm).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left ((roots_limit ht g L).trans
    (mul_le_mul_of_nonneg_right (class_bound hg n L D) ht.nn)) (by norm_num : (0:ℝ)≤2)).trans
  exact le_of_eq (by ring)

end
end A262954.Window

