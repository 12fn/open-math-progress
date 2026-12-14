import Fast
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem ratio_scale {u : ℕ} (hu : 5 ≤ u) : 40*u^3 < 2^(5*u-12) := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [show 5*(u+1)-12=5*u-12+5 by omega,pow_add]
    have hh : (u+1)^3 ≤ (2*u)^3 := Nat.pow_le_pow_left (by omega) _
    nlinarith only [hh,ih,Nat.zero_le (u^3)]

theorem ratio_power {u P : ℕ} (hu : 5 ≤ u) (hl : Nat.log 2 P < 40*(u+1)) :
    P^20 ≤ 2^(40*u^3) := by
  have hh : 20*(u+1) ≤ u^3 := by
    have := Nat.pow_le_pow_left hu 2
    nlinarith
  apply (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) P).le 20).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem ratio_lower {k u : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hu : 1 ≤ u) (hl : 30*u+24+2*k ≤ Nat.log 2 (X b)) :
    2^(40*u^3)*gapProd b n < volume b n := by
  have hh := h.fast_log hc hk (5*u)
  let M := (fast b n (5*u)).card
  have hm : 2*u < M.sqrt := by unfold M; omega
  have hv := (Nat.pow_lt_pow_left hm (by decide : 2 ≠ 0))
  rw [sq M.sqrt] at hv
  have h1 := hv.trans_le (Nat.sqrt_le _)
  have he : 40*u^3 < 2*(5*u)*M := by
    linarith only [Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < 10*u)]
  exact (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) he)
    (gapProd_pos b n)).trans_le (h.fast_product _)

theorem cubic_ratio (hc : ¬(X n).Prime) :
    2^(40*(Nat.log 2 (X b)/40)^3)*gapProd b n < 2^K b n * volume b n := by
  let u := Nat.log 2 (X b)/40
  have hl := h.log_lower hc
  have hu : 5 ≤ u := by unfold u; omega
  by_cases hk : K b n+1 ≤ 2^(5*u-12)
  · have hv := h.ratio_lower hc hk (by omega : 1 ≤ u)
      (by unfold u; omega)
    exact hv.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hv : gapProd b n ≤ volume b n := by simpa using h.fast_product 0
  have ht : 40*u^3 < K b n := (ratio_scale hu).trans_le (by omega)
  exact (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) ht)
    (gapProd_pos b n)).trans_le (Nat.mul_le_mul_left _ hv)

theorem ratio_twenty (hc : ¬(X n).Prime) :
    (X b)^20*gapProd b n < 2^K b n*volume b n := by
  have hl := h.log_lower hc
  have hu := ratio_power (P:=X b) (u:=Nat.log 2 (X b)/40) (by omega) (by omega)
  exact (Nat.mul_le_mul_right _ hu).trans_lt (h.cubic_ratio hc)

theorem ratio_twenty' (hc : ¬(X n).Prime) (hk : K b n ≤ 2^20) :
    (X b)^20*gapProd b n < volume b n := by
  have hl := h.log_lower hc
  have hk' : K b n+1 ≤ 2^21 := by omega
  by_cases hn : Nat.log 2 (X b) < 250
  · have hpow : (X b)^20 ≤ 2^(40*5^3) := by
      apply (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)).le 20).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul_right _ hpow).trans_lt
      (h.ratio_lower hc hk' (by decide : 1 ≤ 5) (by omega))
  let u := Nat.log 2 (X b)/40
  have hu := ratio_power (P:=X b) (u:=u) (by unfold u; omega) (by unfold u; omega)
  exact (Nat.mul_le_mul_right _ hu).trans_lt
    (h.ratio_lower hc hk' (by unfold u; omega : 1 ≤ u) (by unfold u; omega))

end Cycle

theorem of_ratio (hf : ∀ b n, Restrictions b n →
    2^K b n*volume b n ≤ (X b)^20*gapProd b n ∨
      (K b n ≤ 2^20 ∧ volume b n ≤ (X b)^20*gapProd b n)) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_restrictions
  intro b n hr
  by_contra hc
  rcases hf b n hr with h|⟨hk,hg⟩
  · exact not_lt_of_ge h (hr.chain.ratio_twenty hc)
  · exact not_lt_of_ge hg (hr.chain.ratio_twenty' hc hk)

end ZeroSpacing

