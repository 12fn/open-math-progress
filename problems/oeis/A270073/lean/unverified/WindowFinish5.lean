import WindowPrime5
namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

open Real

theorem saving [Fact p.Prime] (hp : p%8=7) :
    ∃ m : ℕ, 0< m ∧ log m≤607/1250*log p+1921 ∧ Good (p*m) := by
  have h₀ := (Fact.out : p.Prime).pos
  obtain ⟨L,hl,h₁,h₂⟩ := parameter h₀
  by_cases he : 100≤log L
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
    (show (p:ℝ)≤(L:ℝ)^100 by exact_mod_cast h₁)
  rw [log_pow] at hu
  norm_num at hu
  obtain ⟨m,hm,ht,hg⟩ := Boxes.saving hp
  exact ⟨m,hm,by linarith only [hu,ht,he],hg⟩

theorem prime_bound {m : ℕ} (h : MinimalFailure p m) (hp : p.Prime) :
    log m≤607/1250*log p+1921 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk,ht,hg⟩ := saving (p:=p) (by have := h.residual.prime_case hp;omega)
  have hm := h.least.positive
  exact (log_le_log (by positivity) (by exact_mod_cast h.least.least k hk hg)).trans ht

theorem root_bound {m : ℕ} (h : MinimalFailure p m) :
    log m≤1/2*log p+1921 := by
  by_cases hp : p.Prime
  · have hl : 1≤(p:ℝ) := by exact_mod_cast hp.pos
    linarith [prime_bound h hp,log_nonneg hl]
  have ht := (Nat.pow_le_pow_left h.first 2).trans (Nat.minFac_sq_le_self (by have := h.large;omega) hp)
  have hm := h.least.positive
  have hv := log_le_log (by positivity : 0<(m:ℝ)^2)
    (by exact_mod_cast ht : (m:ℝ)^2≤p)
  rw [log_pow] at hv
  norm_num at hv
  linarith

end FourSquareRefinement.Window
