import PrefixSquare
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k N : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem early_number (cut : EarlyCut b n j) {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b j ≤ c*B b) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 ≤ 18496+12995*E.card := by
  have hu : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  have hs : B b ^ 2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    apply (Nat.sqrt_le _).trans
    unfold X
    omega
  apply h.early_square cut _ hN
  suffices (2*21^N*expense E b j)^2 ≤ (20^N*X b)^2 by
    by_contra! hlt
    exact not_lt_of_ge this (Nat.pow_lt_pow_left hlt (by decide))
  calc
    _ ≤ (2*21^N*(c*B b))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hd) _
    _ = (2*21^N*c)^2*B b^2 := by rw [← mul_assoc,mul_pow]
    _ ≤ (2*21^N*c)^2*(12*X b) := Nat.mul_le_mul_left _ hs
    _ = 12*(2*21^N*c)^2*X b := by ring
    _ ≤ ((20^N)^2*X b)*X b := Nat.mul_le_mul_right _ (hv.trans (Nat.mul_le_mul_left _ hu))
    _ = _ := by ring


theorem event_duration (hi : i ∈ events b n) : i-b ≤ (K b i+1)*B b := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
  have hp : 1 < C i := by unfold C X;omega
  have hq := (Nat.minFac_prime hp.ne').one_lt
  have hsq : (C i).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self hp.le (h.jump_comp hl hr hg))).trans
      (Nat.sqrt_le_sqrt (h.candidate_cap hl hr.le))
  have ht := h.duration_at (events b i) hl hr.le hq (Nat.minFac_dvd _)
  rw [kept_complement,sdiff_self,show (⊥ : Finset ℕ)=∅ from rfl,sum_empty] at ht
  have he := Nat.mul_le_mul_right (B b)
    (show ignored (events b i) i ≤ K b i from (card_filter_le _ _).trans (card_events hl).le)
  rw [Nat.succ_mul]
  omega

variable (cut : EarlyCut b n j)
include cut
theorem early_large (hc : ¬(X n).Prime) (hk : K b j ≤ k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 ≤ 18496+12995*G b j := by
  have hl := (mem_events.mp cut.at_event).1.1
  rw [←root_card hl]
  apply h.early_number cut hc _ hN hv
  have ht := h.event_duration cut.at_event
  have hu := h.root112 hc
  have hv' := root_kept hl le_rfl
  have hh := Nat.mul_le_mul_right (B b) hk
  have hd : j-(b+1) ≤ j-b := by omega
  unfold expense
  linarith only [ht,hu,hv',hh,hd]

theorem early147 (hc : ¬(X n).Prime) : 147 ≤ K b j := by
  by_contra! hh
  have hx := h.early_large cut hc (show K b j ≤ 150 by omega) (by decide : 160 ≤ 1387)
    (by decide +kernel)
  have hl := (mem_events.mp cut.at_event).1.1
  have hs : overRoot b j ⊆ events b j := by
    intro i hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    have := h.root112 hc
    exact mem_filter.mpr ⟨hi,by omega⟩
  have ht := card_le_card hs
  rw [root_card hl,card_events hl] at ht
  omega

theorem early139 (hc : ¬(X n).Prime) (hk : K b j ≤ 1000) : 139 ≤ G b j := by
  have := h.early_large cut hc hk (by decide : 160 ≤ 1348) (by decide +kernel)
  omega

theorem early111 (hc : ¬(X n).Prime) (hk : K b j ≤ 10^6) : 111 ≤ G b j := by
  have := h.early_large cut hc hk (by decide : 160 ≤ 1207) (by decide +kernel)
  omega

theorem early86 (hc : ¬(X n).Prime) (hk : K b j ≤ 10^9) : 86 ≤ G b j := by
  have := h.early_large cut hc hk (by decide : 160 ≤ 1065) (by decide +kernel)
  omega
end Cycle
end ZeroSpacing
