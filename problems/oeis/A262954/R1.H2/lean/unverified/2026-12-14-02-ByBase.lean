import FreeBase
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

def atMostOne (B : ℕ) := {n ∈ range (2^(4*B)) |
    8*n+1 < 2^(4*B) ∧ OMA.S_oeis_a262954.a n ≤ 1}

theorem atMostOne_mem :
    n∈atMostOne B ↔ 8*n+1 < 2^(4*B) ∧ OMA.S_oeis_a262954.a n ≤ 1 := by
  rw [atMostOne,mem_filter,mem_range,and_iff_right_of_imp];omega

theorem exponent_of_base (hl : 4*j < bits m) (he : k^4*(8*m+1)<2^(4*B)) (hj : j≤B) :
    k<2^(B-j) := by
  have hm := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4*j≤bits m-1)).trans
    (bits_low m)
  by_contra! h
  have hn := Nat.mul_le_mul (Nat.pow_le_pow_left h 4) hm
  rw [← pow_mul,← pow_add,show (B-j)*4+4*j=4*B by omega] at hn
  exact he.not_ge hn

theorem by_base (B : ℕ) : atMostOne B ⊆ shortBlock B ∪
    (range (B+1)).biUnion (fullBlock B) := by
  intro n hn
  obtain ⟨hl,ha⟩ := atMostOne_mem.mp hn
  obtain ⟨m,k,he,hf,hm⟩ := free_of_small ha
  have hs : outValue (m,k)=n := by simp only [outValue,← he];omega
  rw [he] at hl
  have hk := exponent_of_base (j:=0) (by simp [bits]) hl (Nat.zero_le _)
  rw [mem_union]
  rcases le_or_gt (bits m) (2*B) with hb|hb
  · left
    have hq := (Majority.precision m).trans (Nat.pow_le_pow_right (by decide) hb)
    exact mem_image.mpr ⟨(m,k),mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr hk⟩,hs⟩
  right
  have ht : 8*m+1 < 2^(4*B) := (Nat.le_mul_of_pos_left _ (by
    by_contra! h
    have : k^4=0 := by omega
    rw [this,zero_mul] at he;omega : 0<k^4)).trans_lt hl
  have hq : bits m ≤ 4*B := by
    by_contra! h
    exact ht.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : 4*B≤bits m-1)).trans (bits_low _))
  let j := (bits m+3)/4
  have hj : j≤B := by unfold j;omega
  have hj' : 4*(j-1)<bits m := by unfold j;omega
  have hh := exponent_of_base hj' hl (by omega)
  rw [show B-(j-1)=B-j+1 by omega] at hh
  have hv : m∈baseBlock B j := mem_biUnion.mpr ⟨bits m,mem_Ioc.mpr
    ⟨by omega,by unfold j;omega⟩,smallShell_mem.mpr ⟨rfl,hf,hm⟩⟩
  exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_image.mpr
    ⟨(m,k),mem_product.mpr ⟨hv,mem_range.mpr hh⟩,hs⟩⟩

end
end A262954.Window
