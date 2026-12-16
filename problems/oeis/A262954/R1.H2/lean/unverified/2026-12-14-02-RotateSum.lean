import RotateBij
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

theorem orbit_card (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hs : Squarefree (p.gcd (8*n+1))) (hy : y∈blocked n p) :
    (orbit n p).card = (blocked n p).card := by
  obtain ⟨he,hi⟩ := orbit_bij hw hd ho hs hy
  exact (card_image_of_injOn hi).symm.trans (congrArg card he)

theorem orbit_sum (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hs : Squarefree (p.gcd (8*n+1))) (hy : y∈blocked n p) (a : ℕ) :
    ∑ r ∈ orbit n p, conj (psi p (a*r*y)) =
    (orbit n p).card * rootAmp n p a := by
  obtain ⟨he,hi⟩ := orbit_bij hw hd ho hs hy
  have hc : ((blocked n p).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨y,hy⟩)
  rw [orbit_card hw hd ho hs hy,rootAmp,rootAvg,mul_div_cancel₀ _ hc,← he,sum_image hi]
  apply sum_congr rfl
  intro r _
  rw [mul_assoc]
  exact congrArg (starRingEnd ℂ) (psi_eq (by omega : 0<p)
    ((show r*y%p ≡ r*y [MOD p] from Nat.mod_mod ..).symm.mul_left a))

theorem reduce_root (hd : g∣q) (hg : 0<g) (hx : x∈blocked n q) :
    x%g ∈ blocked n g := by
  have hm : x%g ≡ x [MOD g] := Nat.mod_mod ..
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hg),
    ((hm.pow 4).mul_left _).trans ((mem_filter.mp hx).2.of_dvd hd)⟩

def matchesAt (g x y : ℕ) : ℂ := if x ≡ y [MOD g] then 1 else 0

theorem matches_repeats (g x : ℕ) : Wide.repeats g (matchesAt g x) := by
  intro y z h
  simp only [matchesAt]
  exact if_congr ⟨fun ha => ha.trans h,fun ha => ha.trans h.symm⟩ rfl rfl

theorem matches_unit (hd : g∣q) (hg : 0<g) (hx : x∈blocked n q) :
    ∑ y ∈ blocked n g, matchesAt g x y = 1 := by
  rw [sum_eq_single_of_mem (x%g) (reduce_root hd hg hx)]
  · exact if_pos (show x ≡ x%g [MOD g] from (Nat.mod_mod ..).symm)
  intro y hy h
  exact if_neg fun hxy => h ((Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)).symm.trans
    (show x%g=y%g from hxy).symm)

theorem matches_lift (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hg : g∣p) (hq : g∣q) (hx : x∈blocked n q) :
    ∑ y ∈ blocked n p, matchesAt g x y =
    ((blocked n p).card:ℂ) / (blocked n g).card := by
  have h₀ := Nat.pos_of_dvd_of_pos hg (by omega : 0<p)
  obtain ⟨k,rfl⟩ := hg
  rw [Wide.lift_induction hw h₀ hd (odd_dvd ho (dvd_mul_left k g)) (matches_repeats g x),
    rootAvg,matches_unit hq h₀ hx,← mul_div_assoc,mul_one]

end
end A262954.Window

