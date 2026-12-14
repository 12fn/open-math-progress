import R6ch
open OMA.S_oeis_a262954
namespace A262954
namespace Spectrum
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (branch interval)
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

set_option exponentiation.threshold 1000
theorem cutoff_est (hs : suitable Z m S) (ht : S ⊆ roughSet Z X)
    (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hx : X ≤ 8*n+1) (hr : r < m)
    (hn : (2*H)^4 ≤ n) (hb : wide B) (he : 8*n+1 ≤ 2^B)
    (hc : cap K ≤ B) (hl : B^246 ≤ len m H r)
    (hw : W = mesh B (len m H r))
    (hv : ∀ z ∈ bins S W, ‖partialSum S W c n m r (freq z)‖ ≤ 1/(B:ℝ)^500) :
    |(↑(∑ d ∈ S, Joint.term c n H m r d):ℝ)| ≤
      (len m H r:ℝ)/(4*(B:ℝ)^241) := by
  subst W
  let L := len m H r
  let W := mesh B L
  let A := L-3*B*W
  obtain ⟨hw,hq,ha⟩ := mesh_spec hb hl
  have hh : A+3*B*W=L := Nat.sub_add_cancel hq
  have hv' := full_est hs ht hg hk (hx.trans hk) hr hn hw hh (by positivity) hv
  rw [Nat.cast_mul,Nat.cast_ofNat] at hv'
  have h₀ : (100:ℝ) ≤ B := by exact_mod_cast hb.1
  have h₁ := edge_cost h₀ (by exact_mod_cast hc : (cap K:ℝ) ≤ B)
    (Nat.cast_nonneg W) (by exact_mod_cast Nat.div_mul_le_self L (B^246) :
      (W:ℝ)*(B:ℝ)^246 ≤ L)
  have h₂ := center_cost h₀ (by exact_mod_cast hw : (0:ℝ) < W)
    (by exact_mod_cast ha : (L:ℝ) ≤ 2*W*(B:ℝ)^246)
  have h₃ := far_cost hb hc (hx.trans he) (by unfold A;exact Nat.sub_le .. : A ≤ L)
  apply hv'.trans
  apply le_trans (add_le_add (add_le_add h₁
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg L))) h₃)
  rw [← mul_div_assoc,mul_one]
  have hp : 0 < (B:ℝ) := by linarith
  change (L:ℝ)/_ + (L:ℝ)/_ + (L:ℝ)/_ ≤ (L:ℝ)/_
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) L]

theorem launch (hs : suitable Z m S) (ht : S ⊆ roughSet Z X)
    (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hx : X ≤ 8*n+1) (hr : r < m)
    (hn : (2*H)^4 ≤ n) (hb : wide (bits n)) (hc : cap K ≤ bits n)
    (hl : (bits n)^246 ≤ len m H r)
    (hv : Flex.errorSize n H m / 2 < |∑ d ∈ S, Joint.term c n H m r d|) :
    let W := mesh (bits n) (len m H r)
    ∃ z ∈ bins S W, 1/(bits n:ℝ)^500 < ‖partialSum S W c n m r (freq z)‖ := by
  let B := bits n
  let L := len m H r
  let W := mesh B L
  have hp : 0 < m := Nat.zero_lt_of_lt hr
  have h₁ : 2 ≤ L := le_trans (by have := hb.1;unfold B;omega : 2 ≤ B)
    ((Nat.le_self_pow (by decide : 246≠0) B).trans hl)
  have h₂ : (L:ℚ) ≤ 2*(H/(m:ℚ)) := by
    have hh : (2:ℚ) ≤ L := by exact_mod_cast h₁
    linarith only [hh,(abs_le.mp (len_error (H:=H) (r:=r) hp)).2]
  have h₃ : (L:ℚ)/(4*(B:ℚ)^241) ≤ Flex.errorSize n H m/2 := by
    have : 0 < B := lt_of_lt_of_le (by decide : 0<100) hb.1
    change _ ≤ H/(m:ℚ)/(B:ℚ)^241/2
    field_simp at h₂ ⊢
    linarith
  dsimp only
  by_contra! h
  have he : 8*n+1 ≤ 2^bits n := (Nat.lt_pow_succ_log_self (by decide) _).le
  have h₄ := cutoff_est hs ht hg hk hx hr hn hb he hc hl rfl h
  rw [← Rat.cast_abs] at h₄
  apply hv.not_ge
  apply le_trans _ h₃
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_natCast]
  exact h₄

end
end Spectrum

end A262954
