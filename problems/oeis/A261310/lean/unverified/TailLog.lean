import FineLog
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem square_le_exp {u : ℕ} (hu : 6 ≤ u) : (u+1)^2 ≤ 2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih => rw [pow_succ 2 u]; nlinarith

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem log_lower (hc : ¬(X n).Prime) : 222 ≤ Nat.log 2 (X b) := by
  have hx : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by unfold X; omega)).mpr
    ((show 2^222 ≤ X N₂ by decide +kernel).trans hx)

theorem count_log (hc : ¬(X n).Prime) :
    (Nat.log 2 (X b))^2 < 196*K b n := by
  have hmin := h.log_lower hc
  have hs : 19 ≤ (K b n).sqrt := Nat.le_sqrt.mpr (by have := h.jumps387 hc; omega)
  have hk : K b n+1 ≤ 2^(K b n).sqrt := by
    apply le_trans _ (square_le_exp (by omega))
    rw [sq]
    exact Nat.lt_succ_sqrt _
  have hr : max (G b n).sqrt 2 ≤ (K b n).sqrt := max_le (Nat.sqrt_le_sqrt (counts_le h.lt).1)
    (by omega)
  have h1 := (h.precise_large hc).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2))
  rw [← pow_mul,← pow_add] at h1
  have h2 := log_from_power (by unfold X; omega) h1
  have h3 : Nat.log 2 (X b) < 14*(K b n).sqrt := by omega
  have h4 := Nat.pow_lt_pow_left h3 (by decide : 2 ≠ 0)
  rw [mul_pow,sq (K b n).sqrt] at h4
  exact h4.trans_le (Nat.mul_le_mul_left 196 (Nat.sqrt_le _))

theorem large_log (hc : ¬(X n).Prime) (hk : (K b n)^4 ≤ X b) :
    (Nat.log 2 (X b))^2 < 729*G b n := by
  have hl := h.log_lower hc
  have hp : 0 < X b := by unfold X; omega
  have hmin : 1 ≤ K b n := by have := h.jumps387 hc; omega
  have h1 : (K b n+1)^4 ≤ 16*X b := by
    calc
      _ ≤ (2*K b n)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 16*(K b n)^4 := by rw [mul_pow]; norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hk
  have h2 := Nat.pow_lt_pow_left (h.precise_large hc) (by decide : 2 ≠ 0)
  rw [mul_pow,← pow_mul,← pow_mul] at h2
  have he : (X b)^2 < 2^(10*max (G b n).sqrt 2*2+52)*X b := by
    apply h2.trans_le
    rw [show 10*max (G b n).sqrt 2*2+52=(10*max (G b n).sqrt 2+24)*2+4 by omega,
      pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ h1
  rw [sq] at he
  have h3 := log_from_power hp (Nat.lt_of_mul_lt_mul_right he)
  have hv : Nat.log 2 (X b) < 27*(G b n).sqrt := by omega
  have h4 := Nat.pow_lt_pow_left hv (by decide : 2 ≠ 0)
  rw [mul_pow,sq (G b n).sqrt] at h4
  exact h4.trans_le (Nat.mul_le_mul_left 729 (Nat.sqrt_le _))

end Cycle

theorem of_fine_growth (hf : ∀ b n, Restrictions b n →
    196*K b n ≤ (Nat.log 2 (X b))^2 ∨
    ((K b n)^4 ≤ X b ∧ 729*G b n ≤ (Nat.log 2 (X b))^2)) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_restrictions
  intro b n hr
  by_contra hc
  rcases hf b n hr with h|⟨hk,hg⟩
  · exact not_lt_of_ge h (hr.chain.count_log hc)
  · exact not_lt_of_ge hg (hr.chain.large_log hc hk)

end ZeroSpacing
