import JointPhase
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

theorem root_divides (hl : l∣q) (hm : l∣8*n+1) (hs : Squarefree l) (hx : x∈blocked n q) :
    l∣x := by
  have h₈ : l.Coprime 8 := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by
    by_contra! ha
    have := (show 2∣l by omega).trans hm
    omega))).pow_right 3
  have hv := ((mem_filter.mp hx).2.dvd_iff hl).mpr hm
  exact (hs.dvd_pow_iff_dvd (by decide : 4≠0)).mp (h₈.dvd_of_dvd_mul_left hv)

theorem agree_of_dvd (hm : q.gcd p ∣ 8*n+1) (hs : Squarefree (q.gcd p)) :
    agreeSet n q p = pairsAt n q p := by
  apply filter_true_of_mem
  intro z hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  exact (Nat.modEq_zero_iff_dvd.mpr (root_divides (Nat.gcd_dvd_left ..) hm hs hx)).trans
    (Nat.modEq_zero_iff_dvd.mpr (root_divides (Nat.gcd_dvd_right ..) hm hs hy)).symm

theorem singular_pair (hs : shallow n D) (hq : 0<q) (hp : 0<p) (hl : q≤D)
    (hb : q.Coprime b) (ha : a≤p) (hu : rootAmp n q b≠0) (hm : q.gcd p ∣ 8*n+1) :
    rootAmp n q b * conj (rootAmp n p a) =
    rootAmp n (q.lcm p) (joined q b p (p-a)) := by
  have hh := (active_squarefree hs hq hl hb hu).squarefree_of_dvd
    (Nat.dvd_gcd (Nat.gcd_dvd_left ..) hm)
  rw [rootAmp_conj hp ha,all_agree hq hp (agree_of_dvd hm hh)]

end
end A262954.Window

