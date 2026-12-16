import Marginal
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

theorem rotated_avg (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hs : Squarefree (p.gcd (8*n+1))) (hq : 0<q) (hy : y∈blocked n p)
    (hx : x∈blocked n q) (b a : ℕ) :
    rootAmp n q b * rootAmp n p a =
     (∑ r ∈ orbit n p, rootAmp n (q.lcm p) (joined q b p (a*r))) / (orbit n p).card := by
  have hp : 0<p := by omega
  have h₁ := agree_ne hw hd ho hy hx
  have h₂ : ((orbit n p).card:ℂ) ≠ 0 := by
    rw [orbit_card hw hd ho hs hy]
    exact Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨y,hy⟩)
  have hj (r : ℕ) : rootAmp n (q.lcm p) (joined q b p (a*r)) =
      (∑ z ∈ agreeSet n q p,doublePhase q b p (a*r) z) / (agreeSet n q p).card := by
    rw [agree_phase hq hp,agree_card hq hp]
    rfl
  simp only [hj,← sum_div]
  rw [rotate_phase_sum hw hd ho hs hx]
  field_simp

theorem active_nonempty (ha : rootAmp n q b ≠ 0) : (blocked n q).Nonempty := by
  by_contra! h
  simp [rootAmp,rootAvg,h] at ha

def jointAmp (n q b p a : ℕ) :=
   (∑ r ∈ orbit n p, rootAmp n (q.lcm p) (joined q b p ((p-a)*r))) / (orbit n p).card

theorem shared_avg (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hq : 0<q) (ha : a≤p) (hc : p.Coprime a)
    (hv : rootAmp n q b ≠ 0) (hu : rootAmp n p a ≠ 0) :
    rootAmp n q b * conj (rootAmp n p a) = jointAmp n q b p a := by
  have hp : 0<p := by omega
  obtain ⟨y,hy⟩ := active_nonempty hu
  obtain ⟨x,hx⟩ := active_nonempty hv
  rw [rootAmp_conj hp ha]
  exact rotated_avg hw hd ho (active_squarefree hw hp hd hc hu) hq hy hx _ _

end
end A262954.Window

