import HighUse5
namespace FourSquareRefinement.High
open Finset Real Window
variable {p q L M N : ℕ}
section
variable [Fact p.Prime]
theorem gain (hp : p%8=7) (hl : 0<L) (he : 30≤log L)
    (h₁ : 100^256*p≤L^256) (h₂ : L^256≤200^256*p) :
    ∃ q, Sieve.Eligible p q ∧ log (2*(q:ℝ))≤10319/32000*log p+1164 := by
  have hu := full_count (by omega : p%4=3) h₁ h₂ hl he
  have hk : L^68<p := by
    have hh := giant hl he
    have := (margin hh (by decide : 68≤131)).trans_le (power_room hh h₂)
    omega
  obtain ⟨q,hq,ht⟩ := new_prime hp hk (by positivity) hu
  refine ⟨q,hq,?_⟩
  push_cast at ht
  rw [log_mul (by norm_num) (by positivity : ((L:ℝ)^68)^2≠0),log_pow,log_pow] at ht
  norm_num at ht
  linarith only [ht,param_log (Fact.out : p.Prime).pos hl h₂,log_two_lt_d9]

end

theorem saving [Fact p.Prime] (hp : p%8=7) :
    ∃ m : ℕ, 0< m ∧ log m≤10319/32000*log p+2900 ∧ Good (p*m) := by
  have h₀ := (Fact.out : p.Prime).pos
  obtain ⟨L,hl,h₁,h₂⟩ := parameter h₀
  by_cases he : 30≤log L
  · obtain ⟨q,hq,ht⟩ := gain hp hl he h₁ h₂
    have h : ∃ m : ℕ, 0< m ∧ m≤2*q ∧ Good (p*m) := by
      rcases lt_or_ge q p with hq'|hq'
      · have h₂' := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr hp)
        obtain ⟨a,b,hf,_⟩ := Sieve.leastEdge h₂' hq
        obtain ⟨m,hm,hm',hz⟩ := Sieve.edgeBound (by omega) hf (by omega)
        exact ⟨m,hm,by omega,ofZeroCross hz⟩
      exact ⟨p,h₀,by omega,ofTwoSquares (u:=p) (v:=0) (by ring)⟩
    obtain ⟨m,hm,hb,hg⟩ := h
    exact ⟨m,hm,(log_le_log (by positivity) (show (m:ℝ)≤2*q by exact_mod_cast hb)).trans (by linarith only [ht]),hg⟩
  have hu := log_le_log (show 0<(p:ℝ) by positivity)
    (show (p:ℝ)≤(L:ℝ)^256 by exact_mod_cast (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h₁))
  rw [log_pow] at hu
  norm_num at hu
  obtain ⟨m,hm,ht,hg⟩ := Boxes.saving hp
  exact ⟨m,hm,by linarith only [hu,ht,he],hg⟩

theorem prime_bound {m : ℕ} (h : MinimalFailure p m) (hp : p.Prime) :
    log m≤10319/32000*log p+2900 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk,ht,hg⟩ := saving (p:=p) (by have := h.residual.prime_case hp;omega)
  have hm := h.least.positive
  exact (log_le_log (by positivity) (by exact_mod_cast h.least.least k hk hg)).trans ht


end FourSquareRefinement.High
