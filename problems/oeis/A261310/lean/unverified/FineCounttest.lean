import FineSquare
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def overRoot (b t : ℕ) := (Ico (b+1) t).filter fun i => B b < g i

theorem root_card {b t : ℕ} (ht : b < t) : (overRoot b t).card = G b t := by
  induction t, ht using Nat.le_induction with
  | base => simp [overRoot,G]
  | succ t ht ih =>
    have hm := mono_L b (show b+1 ≤ t from ht)
    by_cases hg : B b < g t
    · have he : overRoot b (t+1) = insert t (overRoot b t) := by
        ext i
        by_cases hi : i=t
        · subst i; simp [overRoot,ht,hg]
        · simp [overRoot,hi,show i < t+1 ↔ i < t by omega]
      rw [he,card_insert_of_notMem (by simp [overRoot]),ih,G,G,L.eq_2 b t,if_pos hg]
      omega
    · have he : overRoot b (t+1) = overRoot b t := by
        ext i
        by_cases hi : i=t
        · subst i; simp [overRoot,hg]
        · simp [overRoot,show i < t+1 ↔ i < t by omega]
      rw [he,ih,G,G,L.eq_2 b t,if_neg hg,add_zero]

theorem root_kept {b t n : ℕ} (ht : b < t) (hn : t ≤ n) :
    kept (overRoot b n) b t ≤ K b t * B b := by
  induction t, ht using Nat.le_induction with
  | base => simp [kept,K]
  | succ t ht ih =>
    specialize ih (by omega)
    have hj := jmono (show b+1 ≤ t from ht)
    rw [next_kept _ ht]
    unfold K at *
    rw [J.eq_2 t]
    by_cases hg : 1 < g t
    · rw [if_pos hg,show J t+1-J (b+1)=J t-J (b+1)+1 by omega, Nat.add_mul, one_mul]
      apply Nat.add_le_add ih
      split
      · rename_i h
        by_contra! hv
        exact h.2 (mem_filter.mpr ⟨mem_Ico.mpr ⟨ht,hn⟩,hv⟩)
      · omega
    · rw [if_neg hg,if_neg (fun h => hg h.1),add_zero,add_zero]
      exact ih

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem fine_number {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b n ≤ c*B b) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 ≤ 4830*(E.card+1) := by
  have hu : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  have hs : B b ^ 2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    apply (Nat.sqrt_le _).trans
    unfold X
    omega
  apply h.fine_square_cost _ hN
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

theorem fine_heavy {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 ≤ 4830*(G b n+1) := by
  rw [← root_card h.lt]
  apply h.fine_number hc _ hN hv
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

theorem fine_width {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*((k+12)*(k+1)))^2 ≤ (20^N)^2*X N₂) :
    N^2 ≤ 4830*((exceptional b n).card+1) := by
  apply h.fine_number hc _ hN hv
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

theorem jumps387 (hc : ¬(X n).Prime) : 387 ≤ K b n := by
  by_contra! hk
  have := h.fine_heavy hc (show K b n ≤ 386 by omega) (by decide : 160 ≤ 1368)
    (by decide +kernel)
  have := (counts_le h.lt).1
  omega


theorem above376 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) : 376 ≤ G b n := by
  have := h.fine_heavy hc hk (by decide : 160 ≤ 1348) (by decide +kernel)
  omega

theorem incomparable327 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) :
    327 ≤ (exceptional b n).card := by
  have := h.fine_width hc hk (by decide : 160 ≤ 1257) (by decide +kernel)
  omega

theorem above301 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) : 301 ≤ G b n := by
  have := h.fine_heavy hc hk (by decide : 160 ≤ 1207) (by decide +kernel)
  omega

theorem incomparable196 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) :
    196 ≤ (exceptional b n).card := by
  have := h.fine_width hc hk (by decide : 160 ≤ 974) (by decide +kernel)
  omega

theorem above234 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) : 234 ≤ G b n := by
  have := h.fine_heavy hc hk (by decide : 160 ≤ 1065) (by decide +kernel)
  omega

theorem incomparable98 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) :
    98 ≤ (exceptional b n).card := by
  have := h.fine_width hc hk (by decide : 160 ≤ 691) (by decide +kernel)
  omega

end Cycle
end ZeroSpacing

