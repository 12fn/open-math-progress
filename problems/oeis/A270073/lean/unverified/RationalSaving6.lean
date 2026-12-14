import RationalParam6
namespace FourSquareRefinement.RationalSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

open Real
set_option exponentiation.threshold 600 in
theorem saving [Fact p.Prime] (hp : p%8=7) :
    ∃ m : ℕ, 0< m ∧ log m≤9/32*log p+10^27 ∧ Good (p*m) := by
  have h₀ := (Fact.out : p.Prime).pos
  obtain ⟨L,hl,h₁,h₂⟩ := initial h₀
  by_cases he : 10^24≤log L
  · obtain ⟨hu,hv,hw⟩ := big hl he h₂
    obtain ⟨q,hq,ht⟩ := new_prime hu (by omega) hv he hw h₁
    have hq' := ht.trans_lt ((Nat.pow_le_pow_right hl (by decide : 144≤270)).trans_lt hw)
    have h₂' := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr hp)
    obtain ⟨a,b,hf,_⟩ := Sieve.leastEdge h₂' hq
    obtain ⟨m,hm,hm',hz⟩ := Sieve.edgeBound (by omega) hf (by omega)
    have hb : m≤2*L^144 := by omega
    have hs := log_le_log (show 0<(m:ℝ) by positivity)
      (show (m:ℝ)≤2*(L:ℝ)^144 by exact_mod_cast hb)
    rw [log_mul (by positivity) (by positivity),log_pow] at hs
    norm_num at hs
    exact ⟨m,hm,by linarith only [hs,logs h₀ hl h₂,log_two_lt_d9],ofZeroCross hz⟩
  have hu := log_le_log (show 0<(p:ℝ) by positivity)
    (show (p:ℝ)≤(L:ℝ)^512 by exact_mod_cast h₁)
  rw [log_pow] at hu
  norm_num at hu
  exact ⟨p,h₀,by linarith,ofTwoSquares (u:=p) (v:=0) (by ring)⟩

theorem prime_bound {m : ℕ} (h : MinimalFailure p m) (hp : p.Prime) :
    log m≤9/32*log p+10^27 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk,ht,hg⟩ := saving (p:=p) (by have := h.residual.prime_case hp;omega)
  have hm := h.least.positive
  exact (log_le_log (by positivity) (by exact_mod_cast h.least.least k hk hg)).trans ht

theorem seventh {m : ℕ} (h : MinimalFailure p m) (hp : p.Prime) (he : 10^30≤log p) :
    m^7<p^2 := by
  have hm := h.least.positive
  have ht := hp.pos
  suffices (m:ℝ)^7<(p:ℝ)^2 by exact_mod_cast this
  rw [← log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow]
  norm_num
  linarith only [prime_bound h hp,he]

end FourSquareRefinement.RationalSum
