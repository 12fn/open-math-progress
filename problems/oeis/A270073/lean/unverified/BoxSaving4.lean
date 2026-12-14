import BoxGap4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
variable [Fact p.Prime]

theorem small_prime (hp : p%8=7) (hl : side p<p) :
    ∃ q, Sieve.Eligible p q ∧ log (2*(q:ℝ))≤607/1000*log p+706 := by
  have h₄ : p%4=3 := by omega
  have hs := exists_eligible h₄ hl
  let q := (eligible p (side p)).min' hs
  have hq : q ∈ eligible p (side p) := min'_mem _ _
  obtain ⟨he,ht⟩ := eligible_spec.mp hq
  have hu := Sieve.lower_prime hp he
  have hh : ∀ k ∈ eligible p (side p), q-1<k := fun k hk =>
    lt_of_lt_of_le (by omega : q-1<q) (min'_le _ _ hk)
  have h₁ := box_gap hl (by omega : 2≤q-1) (by omega) (target_lower h₄ hl) hh
  have h₂ : log (2*(q:ℝ)) ≤ log ((q-1:ℕ):ℝ)+2 := by
    have hq' : 0<q := by omega
    have h₃ : 2*(q:ℝ) ≤ 3*((q-1:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
      linarith [show (5:ℝ)≤q by exact_mod_cast hu]
    have hv := log_le_log (by positivity) h₃
    rw [log_mul (by norm_num : (3:ℝ)≠0) (by exact_mod_cast (show q-1≠0 by omega))] at hv
    linarith [Real.log_three_lt_d9]
  exact ⟨q,he,by linarith only [h₁,h₂,side_log (Fact.out : p.Prime).pos]⟩

theorem saving (hp : p%8=7) :
    ∃ m : ℕ, 0< m ∧ log m≤607/1000*log p+706 ∧ Good (p*m) := by
  have h₀ := (Fact.out : p.Prime).pos
  by_cases hl : side p<p
  · obtain ⟨q,he,ht⟩ := small_prime hp hl
    have h : ∃ m : ℕ, 0< m ∧ m≤2*q ∧ Good (p*m) := by
      rcases lt_or_ge q p with hq|hq
      · have h₂ := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr hp)
        obtain ⟨a,b,hf,hb⟩ := Sieve.leastEdge h₂ he
        obtain ⟨m,hm,hm',hz⟩ := Sieve.edgeBound (by omega) hf (by omega)
        exact ⟨m,hm,by omega,ofZeroCross hz⟩
      exact ⟨p,h₀,by omega,ofTwoSquares (u:=p) (v:=0) (by ring)⟩
    obtain ⟨m,hm,hb,hg⟩ := h
    exact ⟨m,hm,(log_le_log (by positivity) (by exact_mod_cast hb)).trans ht,hg⟩
  have ht : p≤2^63 := by
    have h : p^2≤2^63*p := (Nat.pow_le_pow_left (le_of_not_gt hl) 2).trans (by
      linarith [side_limit h₀,sq_nonneg (side p)])
    rw [sq] at h
    exact Nat.le_of_mul_le_mul_right h h₀
  have he := log_le_log (by positivity : 0<(p:ℝ))
    (by exact_mod_cast ht : (p:ℝ)≤2^63)
  rw [log_pow] at he
  norm_num at he
  exact ⟨p,h₀,by linarith [Real.log_two_lt_d9],ofTwoSquares (u:=p) (v:=0) (by ring)⟩


end FourSquareRefinement.Boxes
