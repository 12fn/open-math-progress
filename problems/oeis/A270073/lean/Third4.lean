import ThirdBound4
namespace FourSquareRefinement.Sieve
open Finset BoxCount
variable {p : ℕ} [Fact p.Prime] {q Y : ℕ}

open Real

lemma third_bound (hp : p%8=7) :
    ∃ q, Eligible p q ∧ (2*q)^3 ≤ 2^256*p^2 := by
  obtain ⟨q,hq,ht⟩ := third_min_log hp
  have hpos := hq.1.pos
  have hp' := (Fact.out : p.Prime).pos
  have hu : (2*(q:ℝ))^3 ≤ 2^256*(p:ℝ)^2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    norm_num
    linarith only [ht,Real.log_two_gt_d9,Real.log_two_lt_d9]
  exact ⟨q,hq,by exact_mod_cast hu⟩

theorem third_multiple (hp : p%8=7) :
    ∃ m : ℕ, 0 < m ∧ m^3≤2^256*p^2 ∧ Good (p*m) := by
  obtain ⟨q,hq,ht⟩ := third_bound hp
  rcases lt_or_ge q p with hl|hl
  · have h₂ := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr hp)
    obtain ⟨a,b,he,hb⟩ := leastEdge h₂ hq
    obtain ⟨m,hm,hm',hz⟩ := edgeBound (by omega) he (hb.trans_lt hl)
    exact ⟨m,hm,(Nat.pow_le_pow_left (by omega : m≤2*q) 3).trans ht,ofZeroCross hz⟩
  exact ⟨p,(Fact.out : p.Prime).pos,(Nat.pow_le_pow_left (by omega : p≤2*q) 3).trans ht,
    ofTwoSquares (u:=p) (v:=0) (by ring)⟩

theorem third {n m : ℕ} (h : MinimalFailure n m) :
    m^3≤2^256*n^2 := by
  by_cases hn : n.Prime
  · have : Fact n.Prime := ⟨hn⟩
    have hr := h.residual.prime_case hn
    obtain ⟨k,hk,he,hg⟩ := third_multiple (p:=n) (by omega)
    exact (Nat.pow_le_pow_left (h.least.least k hk hg) 3).trans he
  have hl := h.large
  have ht := (Nat.pow_le_pow_left h.first 2).trans (Nat.minFac_sq_le_self (by omega) hn)
  have hv : m≤n := h.first.trans (Nat.minFac_le (by omega))
  rw [pow_succ m 2]
  exact (Nat.mul_le_mul ht hv).trans (by rw [← sq];exact Nat.le_mul_of_pos_left _ (by positivity))

end FourSquareRefinement.Sieve
