import R51
namespace A239428.Grid
open OMA.S_oeis_a239428 A239428.Sift A239428.Ramp
open Triple (order depth)
open Finset Filter
open scoped Classical

theorem loss {A : ℝ} {N h l r : ℕ} {L R : Finset ℕ}
    (hf : Frame A N L R) (hl : l ∈ L) (hr : r ∈ R) (hc : R.card = h) :
    (ordered (l+r)).card ≤ (rows N h R l r).card +
      (4 + (thin (l+r) h).card) + (2*depth (order N)+2*h) := by
  have h₁ := ends_cover (l+r)
  have h₂ := ordered_small (frame_info hf hl hr).2.2
  have h₃ : ends (l+r) ⊆ thick (l+r) h ∪ thin (l+r) h := by
    intro x hx
    simp only [thick,thin,mem_union,mem_filter,hx,true_and]
    tauto
  have h₄ := (card_le_card h₃).trans (card_union_le ..)
  have h₅ := le_card_sdiff (discard N R l r) (thick (l+r) h)
  have h₆ := discarded (r := r) hf hl
  unfold rows
  omega

theorem row_bound {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order N)^3 →
    ∀ L R : Finset ℕ, Frame A N L R → R.card = h →
    ∀ l ∈ L, ∀ r ∈ R,
      (N:ℝ) < 8*A*(order N:ℝ)^2*(rows N h R l r).card := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (thin_small (by positivity : 0 < 4*A))
  filter_upwards [eventually_ge_atTop M,Triple.order_tends.eventually
    (eventually_ge_atTop 1600),Triple.plain_small (by positivity : 0 < 32*A)]
    with N hN hk hp
  intro h hh L R hf hc l hl r hr
  obtain ⟨⟨hn,hu⟩,ht,_⟩ := frame_info hf hl hr
  let m := l+r
  have h₀ : order N ≤ order m := Nat.log_mono_right hn.le
  have h₁ : order m ≤ 2*order N := by
    have h₁ : order m ≤ Nat.log 2 (2*N) := Nat.log_mono_right hu
    have h₂ : N ≠ 0 := by omega
    rw [mul_comm 2 N,Nat.log_mul_base (by decide) h₂] at h₁
    change order m ≤ order N+1 at h₁
    omega
  have h₂ : (order m:ℝ)^2 ≤ 4*(order N:ℝ)^2 := by
    have ht : (order m:ℝ) ≤ 2*order N := by exact_mod_cast h₁
    nlinarith only [pow_le_pow_left₀ (by positivity) ht 2]
  have h₃ := hM m (by unfold m; omega) h (hh.trans (Nat.pow_le_pow_left h₀ _))
  have h₄ := hp 0 (by simp)
  rw [Nat.cast_zero] at h₄
  have h₅ : (h:ℝ) ≤ depth (order N) := by
    have := Triple.deep_enough hk
    unfold Triple.large at this
    exact_mod_cast (show h ≤ depth (order N) by have := radius hh;omega)
  have h₆ := Nat.cast_le (α := ℝ) |>.mpr (loss hf hl hr hc)
  push_cast at h₆
  change (m:ℝ) < A*(order m:ℝ)^2*(ordered m).card at ht
  have h₇ : (N:ℝ) ≤ m := by exact_mod_cast hn.le
  change ((ordered m).card:ℝ) ≤ (rows N h R l r).card + (4 + (thin m h).card) + _ at h₆
  linarith only [h₃,h₄,ht,h₇,
    mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ A*(order m:ℝ)^2),
    mul_le_mul_of_nonneg_right h₂
      (by positivity : 0 ≤ A*((rows N h R l r).card + (2*(depth (order N):ℝ)+2*h))),
    mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ A*(order N:ℝ)^2),
    show 0 ≤ A*(order N:ℝ)^2 by positivity]
end A239428.Grid
