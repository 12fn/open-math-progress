import R4h
open OMA.S_oeis_a262954
namespace A262954

namespace LowFreq
open Finset Sift Bilinear MainWeight Wave
open Bands (window predict signed modSet)
open scoped Classical ComplexConjugate
noncomputable section
variable {n i j k d a h m r b p s K L A W H Z X Y q : ℕ}
variable {f g : ℕ → ℂ} {B : ℝ}

def band (d W : ℕ) := ((range d).erase 0).filter fun h : ℕ => W*((h:ℤ).bmod d).natAbs < 2*d

theorem kernel_le (hw : 0 < W) (A q : ℕ) (t : ℝ) :
    ‖kernel W A q t‖ ≤ A := by
  have hi : ‖G W t/W‖ ≤ 1 := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
    exact G_le W t
  rw [kernel,_root_.norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hi)).trans (G_le ..)

theorem high_le (hw : 0 < W) (hd : 0 < d) (hh : 2*d ≤ W*((h:ℤ).bmod d).natAbs) :
    ‖G W ((h:ℝ)/d)/W‖ ≤ 1/2 := by
  let z := (h:ℤ).bmod d
  let t := (z:ℝ)/d
  have hi : 2*|z| ≤ (d:ℤ) := by
    have h₁ := Int.le_bmod (x:=(h:ℤ)) hd
    have h₂ := Int.bmod_le (x:=(h:ℤ)) hd
    unfold z
    rcases le_total 0 ((h:ℤ).bmod d) with he | he
    · rw [abs_of_nonneg he]; omega
    · rw [abs_of_nonpos he]; omega
  have ht : 2*|t| ≤ 1 := by
    rw [show t = (z:ℝ)/d from rfl,abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),
      ← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hi
  have hu : (2:ℝ) ≤ W*|t| := by
    rw [show t = (z:ℝ)/d from rfl,abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),
      ← mul_div_assoc,le_div_iff₀ (by positivity)]
    have he : (2:ℤ)*d ≤ (W:ℤ)*|z| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hh
    exact_mod_cast he
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  rw [show (h:ℝ)/d = ((h:ℤ):ℝ)/d by simp,G_period hd]
  change ‖G W t‖ ≤ _
  linarith only [mul_le_mul_of_nonneg_right (G_bound W ht) (Nat.cast_nonneg W),mul_le_mul_of_nonneg_left hu (norm_nonneg (G W t))]

theorem kernel_high (hw : 0 < W) (hd : 0 < d) (hh : h ∈ (range d).erase 0)
    (ho : h ∉ band d W) (A q : ℕ) :
    ‖kernel W A q ((h:ℝ)/d)‖ ≤ A*(1/2:ℝ)^q := by
  have ht : 2*d ≤ W*((h:ℤ).bmod d).natAbs :=
    le_of_not_gt (fun he => ho (mem_filter.mpr ⟨hh,he⟩))
  rw [kernel,_root_.norm_mul,norm_pow]
  exact mul_le_mul (G_le ..) (pow_le_pow_left₀ (norm_nonneg _) (high_le hw hd ht) _)
    (by positivity) (by positivity)


theorem band_location (hw : 0 < W) (hh : h ∈ band d W) :
    h ∈ Icc 1 (2*d/W) ∪ Ico (d-2*d/W) d := by
  obtain ⟨hh,ht⟩ := mem_filter.mp hh
  obtain ⟨ho,hh⟩ := mem_erase.mp hh
  replace hh := mem_range.mp hh
  have hu := (Nat.le_div_iff_mul_le hw).mpr (by rw [mul_comm]; exact ht.le :
    ((h:ℤ).bmod d).natAbs * W ≤ 2*d)
  rw [Int.bmod_def,Int.emod_eq_of_lt (by omega) (by exact_mod_cast hh)] at hu
  rw [mem_union,mem_Icc,mem_Ico]
  split at hu <;> omega

theorem band_size (hw : 0 < W) (d : ℕ) :
    (band d W).card * W ≤ 4*d := by
  have ht := (card_le_card (show band d W ⊆ Icc 1 (2*d/W) ∪ Ico (d-2*d/W) d from
    fun _ hh => band_location hw hh)).trans (card_union_le ..)
  rw [Nat.card_Icc,Nat.card_Ico] at ht
  have he := Nat.sub_le d (2*d/W)
  have hh := Nat.mul_le_mul_right W (by omega : (band d W).card ≤ 2*d/W + 2*d/W)
  rw [add_mul] at hh
  have := Nat.div_mul_le_self (2*d) W
  omega

theorem band_empty (hd : 2*d ≤ W) : band d W = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro h hh
  obtain ⟨hh,ht⟩ := mem_filter.mp hh
  obtain ⟨ho,hh⟩ := mem_erase.mp hh
  replace hh := mem_range.mp hh
  have he : 0 < ((h:ℤ).bmod d).natAbs := by
    rw [Int.bmod_def,Int.emod_eq_of_lt (by omega) (by exact_mod_cast hh)]
    split <;> omega
  exact ht.not_ge (hd.trans (Nat.le_mul_of_pos_right _ he))

end
end LowFreq


end A262954
