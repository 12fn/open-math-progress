import WindowCost5
namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

open Real
variable [Fact p.Prime]

theorem new_prime (hp : p%8=7) (hk : K<p) (hk' : 0<K)
    (ht : 4999*K^2≤10000*(outliers p K).card) :
    ∃ q, Sieve.Eligible p q ∧ log (2*(q:ℝ))≤607/1000*log ((2*K^2:ℕ):ℝ)+679 := by
  have hs : (eligible p K).Nonempty := by
    by_contra! h
    have hh := cover p K
    have he : outliers p K=∅ := by simpa [h] using hh
    rw [he,card_empty] at ht
    have : 0<K^2 := by positivity
    omega
  let q := (eligible p K).min' hs
  have hq : q ∈ eligible p K := min'_mem _ _
  obtain ⟨he,hu⟩ := eligible_spec.mp hq
  have hl := Sieve.lower_prime hp he
  have hh : ∀ k ∈ eligible p K, q-1<k := fun k h =>
    lt_of_lt_of_le (by omega : q-1<q) (min'_le _ _ h)
  have h₁ := final_gap hk (by omega : 2≤q-1) (by omega) ht hh
  have h₂ : log (2*(q:ℝ)) ≤ log ((q-1:ℕ):ℝ)+2 := by
    have hq' : 0<q := by omega
    have h₃ : 2*(q:ℝ) ≤ 3*((q-1:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
      linarith [show (5:ℝ)≤q by exact_mod_cast hl]
    have hv := log_le_log (by positivity) h₃
    rw [log_mul (by norm_num : (3:ℝ)≠0) (by exact_mod_cast (show q-1≠0 by omega))] at hv
    linarith [Real.log_three_lt_d9]
  exact ⟨q,he,by linarith only [h₁,h₂]⟩

theorem gain (hp : p%8=7) (hl : 0<L) (he : 100≤log L)
    (h₁ : p≤L^100) (h₂ : L^100≤2^100*p) :
    ∃ q, Sieve.Eligible p q ∧ log (2*(q:ℝ))≤607/1250*log p+714 := by
  have hu := full_count (by omega : p%4=3) h₁ h₂ hl he
  have hk : L^40<p := by
    have hh := giant hl he
    have := (margin hh (by decide : 40≤54)).trans_le (power_room hh h₂)
    omega
  obtain ⟨q,hq,ht⟩ := new_prime hp hk (by positivity) hu
  refine ⟨q,hq,?_⟩
  push_cast at ht
  rw [log_mul (by norm_num) (by positivity : ((L:ℝ)^40)^2≠0),log_pow,log_pow] at ht
  norm_num at ht
  linarith only [ht,param_log (Fact.out : p.Prime).pos hl h₂,log_two_lt_d9]

end FourSquareRefinement.Window
