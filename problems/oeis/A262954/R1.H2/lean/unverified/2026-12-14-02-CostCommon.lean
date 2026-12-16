import Divided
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

theorem sqdiv (hg : Squarefree (g.gcd (8*n+1))) (hd : d∣g) :
    Squarefree (d.gcd (8*n+1)) :=
  hg.squarefree_of_dvd (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans hd) (Nat.gcd_dvd_right ..))

theorem nearCost_part (hw : 0<W) (ht : TauCap n D u) (hs : shallow n D)
    (hk : D<2^k*W) (hl : g≤D) (ho : g%2=1)
    (hg : Squarefree (g.gcd (8*n+1))) (hj : j∈g.divisors) :
    (∑ i∈dset D j, 1/(i:ℝ)) * (∑ e∈dset D (g/j), nearCost n W e) ≤
      16*har D*u^3 * (2/W+((k:ℝ)+1)/g) := by
  have hd := (Nat.mem_divisors.mp hj).1
  have hp : 0<g := by omega
  have h₀ := Nat.pos_of_dvd_of_pos hd hp
  have h₁ : g/j ∣ g := Nat.div_dvd_of_dvd hd
  have h₂ := Nat.pos_of_dvd_of_pos h₁ hp
  have h₃ := ht.sparse hs ((Nat.le_of_dvd hp h₁).trans hl) (odd_dvd ho h₁) (sqdiv hg h₁)
  have hu := ht.nn
  have hh : 0≤har D := by rw [Mesh.har_eq];exact sum_nonneg fun _ _ => by positivity
  apply (mul_le_mul (dset_har h₀ D) ((nearCost_sum hw h₂ ht hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ)≤16*u))
      (by positivity))) (sum_nonneg fun _ _ => nearCost_nn ..) (by positivity)).trans
  have he : (j:ℝ)*(↑(g/j:ℕ):ℝ) = g := by exact_mod_cast Nat.mul_div_cancel' hd
  calc
    _ = 16*har D*u^3 * (2/W/j+((k:ℝ)+1)/g) := by rw [← he];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left
        (div_le_self (by positivity) (by exact_mod_cast h₀)) _) (by positivity)

theorem common_blockCost (hw : 0<W) (ht : TauCap n D u) (hs : shallow n D)
    (hk : D<2^k*W) (hl : g≤D) (ho : g%2=1)
    (hg : Squarefree (g.gcd (8*n+1))) :
    ∑ q∈dset D g, blockCost n W q ≤
      16*har D*u^4 * (2/W+((k:ℝ)+1)/g) := by
  apply (split_blockCost (by omega : 0<g) n W D).trans
  apply (sum_le_sum (fun j hj => nearCost_part hw ht hs hk hl ho hg hj)).trans
  rw [sum_const,nsmul_eq_mul]
  have hu := ht.nn
  have hh : 0≤har D := by rw [Mesh.har_eq];exact sum_nonneg fun _ _ => by positivity
  apply (mul_le_mul_of_nonneg_right (ht.small hl) (by positivity)).trans
  exact le_of_eq (by ring)

end
end A262954.Window

