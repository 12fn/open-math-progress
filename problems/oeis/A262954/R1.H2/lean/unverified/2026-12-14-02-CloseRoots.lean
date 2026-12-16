import GroupB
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

def TauCap (n D : ℕ) (u : ℝ) := 1≤u ∧ ∀ m ≤ 8*n+1+8*D^4+D, LogBound.tau m ≤ u

theorem TauCap.nn (ht : TauCap n D u) : 0≤u := zero_le_one.trans ht.1

theorem TauCap.small (ht : TauCap n D u) (hd : d≤D) : LogBound.tau d≤u :=
  ht.2 _ (by omega)

theorem TauCap.at_gap (ht : TauCap n D u) (hx : x≤D) : LogBound.tau (gap n x)≤u := by
  apply ht.2
  have := Nat.pow_le_pow_left hx 4
  unfold gap
  omega

theorem TauCap.sparse (ht : TauCap n D u) (hs : shallow n D) (hl : g≤D)
    (ho : g%2=1) (hg : Squarefree (g.gcd (8*n+1))) :
    ((blocked n g).card:ℝ) ≤ u^2 := by
  rcases (blocked n g).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h,card_empty,Nat.cast_zero];exact sq_nonneg _
  let l := g.gcd (8*n+1)
  have hv : l∣8*n+1 := Nat.gcd_dvd_right ..
  have hd : l∣g := Nat.gcd_dvd_left ..
  obtain ⟨e,he⟩ := (show l∣g from hd)
  have hc := gcd_rest hs hl ho (mem_filter.mp hx).2 he rfl
  have hm : e∣g := by rw [he];exact dvd_mul_left ..
  have hp : 0<g := by omega
  have h₀ := Nat.pos_of_dvd_of_pos hd hp
  have h₁ := Nat.pos_of_dvd_of_pos hm hp
  have hk : (blocked n l).card ≤ 1 := by
    have hb := sparse_singular h₀ hv (dvd_refl l) hg
    exact (mul_le_mul_iff_right₀ h₀).mp (by simpa using hb)
  apply le_trans _ (pow_le_pow_left₀ (tau_pos e) (ht.small ((Nat.le_of_dvd hp hm).trans hl)) 2)
  rw [he,blocked_mul h₀ h₁ (hc.of_dvd_right hv).symm,LogBound.tau]
  exact_mod_cast (Nat.mul_le_mul_right _ hk).trans (by
    rw [one_mul]; exact clean_roots (odd_dvd ho hm) hc)

def closeRoots (n d L : ℕ) := (blocked n d).filter fun a => dist d 0 a<L

theorem lift_zero (ha : a∈blocked n d) : 8*(lift d 0 a).natAbs^4 ≡ 8*n+1 [MOD d] := by
  apply Nat.ModEq.trans _ (mem_filter.mp ha).2
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [show 4=2*2 from rfl,pow_mul,sq_abs,← pow_mul]
  exact ((lift_mod d 0 a).pow 4).mul_left _

theorem close_count (hd : 0<d) (hl : d≤D) (n L : ℕ) :
    (closeRoots n d L).card ≤ 2*(rootsOn (range (min L D)) n d).card := by
  let f (a : ℕ) := (decide (0≤lift d 0 a), (lift d 0 a).natAbs)
  have he : (closeRoots n d L).card ≤
      ((univ : Finset Bool) ×ˢ rootsOn (range (min L D)) n d).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨hh,hv⟩ := mem_filter.mp ha
      have ht := dist_half hd 0 a
      unfold dist at hv ht
      refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_range.mpr ?_,lift_zero hh⟩⟩
      change (lift d 0 a).natAbs < min L D
      unfold lift;omega
    intro a ha b hb eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    apply lift_inj (i:=0) (mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1)
      (mem_range.mp (mem_filter.mp (mem_filter.mp hb).1).1)
    simp only [decide_eq_decide] at h₁
    omega
  simpa using he

end
end A262954.Window

