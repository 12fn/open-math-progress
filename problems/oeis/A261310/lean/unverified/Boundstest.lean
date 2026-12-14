import Ranks
import PrefixNext
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def N₂ := 988044551409237390499878970532807851708087837882858527433228332022

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem starts_after (hc : ¬(X n).Prime) : N₂ ≤ b := by
  have hn : N₂ < n := by
    by_contra! hh
    exact hc (Verify.verified64 n (h.pos.trans h.lt.le) hh h.stop)
  by_contra! hh
  exact h.mid _ hh hn Verify.reached64

theorem wide {k w j : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ j) (hj : j ≤ 2^k)
    (hw : 12*(2^w*(14+2*w*k)*(j+1))^2 < X N₂) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) ∧ w < S.card := by
  have hl : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  by_contra! hh
  apply not_le_of_gt hw
  apply (hl.trans (h.narrow_bad hc (show thin b n w from hh) (hk.trans hj))).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (min_le_left _ _)) (Nat.add_le_add_right hk _)) _)

theorem width68 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) ∧ 67 < S.card :=
  h.wide hc hk (k:=30) (by decide) (by decide +kernel)

theorem width78 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) ∧ 77 < S.card :=
  h.wide hc hk (k:=20) (by decide) (by decide +kernel)

theorem prime_of_thin (hk : K b n ≤ 10^9) (hw : thin b n 67) : (X n).Prime := by
  by_contra hc
  obtain ⟨S,h1,h2,h3⟩ := h.width68 hc hk
  exact (not_le_of_gt h3) (hw S h1 h2)

end Cycle
end ZeroSpacing

