import DetPersist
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

def zAmp (n L : ℕ) (h₀ : ℤ) := rootAmp n L (h₀ % L).toNat

theorem zAmp_eq (hl : 0<L) (he : h₀ ≡ b [ZMOD (L:ℤ)]) (n : ℕ) :
    zAmp n L h₀ = rootAmp n L b := by
  apply amp_mod hl
  apply Int.natCast_modEq_iff.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact (show h₀%(L:ℤ) ≡ h₀ [ZMOD (L:ℤ)] from Int.emod_emod ..).trans he

theorem zAmp_shift (hq : 0<q) (hp : 0<p) (ha : a≤p) (n b j : ℕ) :
    zAmp n (q.lcm p) (detZ q b p a+↑(j*spacing q p:ℕ)) =
      rootAmp n (q.lcm p) (joined q b p (p-a)+j*spacing q p) := by
  apply zAmp_eq (Nat.lcm_pos hq hp)
  rw [Nat.cast_add]
  exact (detZ_congr ha q b).add_right _

def atShift (n q b p a j : ℕ) :=
    zAmp n (q.lcm p) (detZ q b p a+↑(j*spacing q p:ℕ))

def rotatesTo (n q b p a r j : ℕ) : Prop :=
    j<q.gcd p ∧ rootAmp n (q.lcm p) (joined q b p ((p-a)*r)) = atShift n q b p a j

def pickShift (n q b p a r : ℕ) :=
    if h : ∃ j, rotatesTo n q b p a r j then Classical.choose h else 0

theorem pickShift_spec (hq : 0<q) (hp : 0<p) (ha : a≤p) (hr : r∈orbit n p) (b : ℕ) :
    rotatesTo n q b p a r (pickShift n q b p a r) := by
  have h : ∃ j, rotatesTo n q b p a r j := by
    obtain ⟨j,hj,he⟩ := shift_exists hq hp (mem_filter.mp hr).2.1 n b (p-a)
    exact ⟨j,hj,he.trans (zAmp_shift hq hp ha n b j).symm⟩
  rw [pickShift,dif_pos h]
  exact Classical.choose_spec h

def multAt (n q b p a j : ℕ) :=
    ((orbit n p).filter (fun r => pickShift n q b p a r = j)).card

def shareAt (n q b p a j : ℕ) : ℝ :=
    (multAt n q b p a j:ℝ) / (orbit n p).card

theorem share_nonneg (n q b p a j : ℕ) : 0 ≤ shareAt n q b p a j := by
  unfold shareAt;positivity

theorem mult_sum (hq : 0<q) (hp : 0<p) (ha : a≤p) (n b : ℕ) :
    ∑ j∈range (q.gcd p),multAt n q b p a j = (orbit n p).card := by
  unfold multAt
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  exact fun r hr => mem_range.mpr (pickShift_spec hq hp ha hr b).1

end
end A262954.Window

