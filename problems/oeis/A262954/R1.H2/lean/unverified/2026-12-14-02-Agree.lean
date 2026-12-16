import OffDiag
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

def pairsAt (n q p : ℕ) := blocked n q ×ˢ blocked n p

def agreeSet (n q p : ℕ) := (pairsAt n q p).filter fun z => z.1 ≡ z.2 [MOD q.gcd p]

def projectTwo (q p t : ℕ) := (t%q,t%p)

theorem project_mem (hq : 0<q) (hp : 0<p) (ht : t₀ ∈ blocked n (q.lcm p)) :
    projectTwo q p t₀ ∈ agreeSet n q p := by
  have hx : t₀%q ≡ t₀ [MOD q] := Nat.mod_mod ..
  have hy : t₀%p ≡ t₀ [MOD p] := Nat.mod_mod ..
  have hr := (mem_filter.mp ht).2
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
      ((hx.pow 4).mul_left _).trans (hr.of_dvd (Nat.dvd_lcm_left ..))⟩,
     mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
      ((hy.pow 4).mul_left _).trans (hr.of_dvd (Nat.dvd_lcm_right ..))⟩⟩,
    (hx.of_dvd (Nat.gcd_dvd_left ..)).trans (hy.symm.of_dvd (Nat.gcd_dvd_right ..))⟩

theorem project_inj (n q p : ℕ) : Set.InjOn (projectTwo q p) (blocked n (q.lcm p)) := by
  intro x hx y hy he
  have h₁ : x ≡ y [MOD q] := (Prod.mk.inj he).1
  have h₂ : x ≡ y [MOD p] := (Prod.mk.inj he).2
  exact (Nat.mod_lcm h₁ h₂).eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
    (mem_range.mp (mem_filter.mp hy).1)

theorem project_image (hq : 0<q) (hp : 0<p) (n : ℕ) :
    (blocked n (q.lcm p)).image (projectTwo q p) = agreeSet n q p := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr fun t ht => project_mem hq hp ht
  rintro ⟨x,y⟩ h
  obtain ⟨h,hxy⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  let t := Nat.chineseRemainder' (show x≡y [MOD q.gcd p] from hxy)
  have hu := Nat.chineseRemainder'_lt_lcm hxy hq.ne' hp.ne'
  refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr hu,Nat.mod_lcm
    (((t.property.1.pow 4).mul_left _).trans (mem_filter.mp hx).2)
    (((t.property.2.pow 4).mul_left _).trans (mem_filter.mp hy).2)⟩,?_⟩
  exact Prod.ext (Eq.trans (show (t:ℕ)%q=x%q from t.property.1) (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1)))
    (Eq.trans (show (t:ℕ)%p=y%p from t.property.2) (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)))

theorem agree_card (hq : 0<q) (hp : 0<p) (n : ℕ) :
    (agreeSet n q p).card=(blocked n (q.lcm p)).card := by
  rw [← project_image hq hp,card_image_of_injOn (project_inj ..)]

end
end A262954.Window

