import PlateauTotal
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Cycle
theorem weighted_sharp {b n N : ℕ} (h : Cycle b n) {E : Finset ℕ}
    (hc : 2 * 21^N * expense E b n ≤ 20^N * X b)
    (hl : 1200 ≤ N) : N^2 < 3875 * E.card := by
  by_contra! hh
  exact Plateau.impossible ⟨hc,hl,hh⟩ h

end ZeroSpacing.Cycle

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem sharp_number {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b n ≤ c*B b) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 < 3875*E.card := by
  have hu : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  have hs : B b ^ 2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    apply (Nat.sqrt_le _).trans
    unfold X
    omega
  apply h.weighted_sharp _ hN
  suffices (2*21^N*expense E b n)^2 ≤ (20^N*X b)^2 by
    by_contra! hlt
    exact not_lt_of_ge this (Nat.pow_lt_pow_left hlt (by decide))
  calc
    _ ≤ (2*21^N*(c*B b))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hd) _
    _ = (2*21^N*c)^2*B b^2 := by rw [← mul_assoc,mul_pow]
    _ ≤ (2*21^N*c)^2*(12*X b) := Nat.mul_le_mul_left _ hs
    _ = 12*(2*21^N*c)^2*X b := by ring
    _ ≤ ((20^N)^2*X b)*X b := Nat.mul_le_mul_right _ (hv.trans (Nat.mul_le_mul_left _ hu))
    _ = _ := by ring

theorem sharp_heavy {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 3875*G b n := by
  rw [← root_card h.lt]
  apply h.sharp_number hc _ hN hv
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X
    omega
  have h2 : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hc
  have h3 := root_kept h.lt (le_refl n)
  unfold expense
  linarith only [h1,h2,h3,Nat.mul_le_mul_right (B b) hk]

theorem sharp_width {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*((k+12)*(k+1)))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 3875*(exceptional b n).card := by
  apply h.sharp_number hc _ hN hv
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X
    omega
  have h2 : T b n ≤ (k+1)*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _))
  have h3 := (kept_threshold h.lt (le_refl n)).trans (Nat.mul_le_mul hk h2)
  unfold T at h2
  unfold expense
  linarith only [h1,h2,h3,Nat.le_mul_of_pos_left (B b) (show 0 < k+1 by omega)]


theorem feedback_sharp {k j c N : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k)
    (hj : j ≤ (giant b n).card) (hs : 288+864*k ≤ 24*c + 853*j)
    (hN : 1200 ≤ N) (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) :
    N^2 < 3875*(giant b n).card := by
  apply h.sharp_number hc _ hN hv
  have ht := h.expense_feedback hc
  have hh : 288+864*K b n ≤ 24*c+853*(giant b n).card := by omega
  linarith only [ht,Nat.mul_le_mul_right (B b) hh]

end ZeroSpacing.Cycle


