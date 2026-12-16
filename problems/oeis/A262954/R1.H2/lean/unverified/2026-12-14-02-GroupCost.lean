import GroupLift

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

variable {K C E F : ℕ}

theorem Cluster.iter (g₀ : Cluster S Z P Q) (hz : 1<Z) (hq : 0<Q) (hk : 0<K)
    (hl : Q^r*Z^16 ≤ Z^K) (n : ℕ) :
    (fuel n S/(4*K))^r*reserve n (Z^16) ≤ bulk (unram n) (P^r) (Q^r*Z^16) := by
  induction r with
  | zero => rw [pow_zero,pow_zero,pow_zero,one_mul,one_mul];exact le_rfl
  | succ r ih =>
    have h₁ := ih ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (Nat.le_succ r))).trans hl)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (fuel_nn n S)
    have hp : 0<P := (Nat.zero_le Z).trans_lt g₀.start
    rw [pow_succ',mul_assoc] at hl
    have h₃ := g₀.lift hz (pow_pos hp r) hl n
    rw [pow_succ' _ r,pow_succ' P r,pow_succ' Q r,mul_assoc Q,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity),mul_assoc,mul_comm _ (4*(K:ℝ))]
    exact h₂.trans h₃

theorem Cluster.reaches (g₀ : Cluster S Z P Q) (e : Choice n Z k) (hk : 13≤k)
    (hq : 0<Q) (hl : Z^(2*k-7)≤P^r) (hh : Q^r≤Z^(2*k)) :
    channel n Z k ((fuel n S/(4*↑(2*k+25:ℕ)))^r) := by
  have hz := e.pos
  have ht : Q^r*Z^16 ≤ Z^(2*k+16) := by rw [pow_add];exact Nat.mul_le_mul_right _ hh
  have hb := ht.trans (Nat.pow_le_pow_right hz (by omega : 2*k+16≤2*k+25))
  exact (g₀.iter (by have := e.lo;omega) hq (by omega) hb n).trans
    (bulk_expand ((origin_left e hk).trans hl) (ht.trans (origin_right e hk)) n)

theorem channel.light (e : Choice n Z k) (h : Season Z k) (hf : ¬GoalAt n)
    (hd : ¬disturbance n Z k) (c : channel n Z k u) : u< minimumRate Z k := by
  by_contra! hv
  have hc : channel n Z k (minimumRate Z k) :=
    (mul_le_mul_of_nonneg_right hv (reserve_nn _ _)).trans c
  exact hd (hc.disturb e h hf)

end
end A262954.LogMean

