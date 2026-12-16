import FlexibleGain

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

open Filter

theorem adequate.force (a : adequate n Z k u) (e : Choice n Z k) (h : Season Z k)
    (hf : ¬GoalAt n) : pressureAt n Z k 0 u ∨ pressureAt n Z k (Z^(k+1)) u := by
  have hh : (4*Z^(k+1))^4≤n := by
    have hi := e.height
    rw [← mul_assoc,show (2:ℕ)*2=4 by decide] at hi;omega
  exact (forced_clean hf hh).imp (a.pressure e h (Nat.zero_le _)) (a.pressure e h le_rfl)

theorem class_test (hm : m%8=1) (hk : 13≤k) :
    ∃ (u : ℝ) (N : ℕ), 0<u ∧ ∀ n≥N, ∀ r, 8*n+1=m*r^2 → ¬GoalAt n →
      ∃ Z, Choice n Z k ∧ Season Z k ∧
        (pressureAt n Z k 0 u ∨ pressureAt n Z k (Z^(k+1)) u) := by
  obtain ⟨u,hu,hh⟩ := target_density hm hk
  obtain ⟨D,hD⟩ := eventually_atTop.mp (hh.and (log_limit.eventually
    (eventually_ge_atTop ((160*12^(2*k+9)+1)/u))))
  obtain ⟨N,hN⟩ := season_at k hk
  refine ⟨u,N+D^(4*k+9),hu,?_⟩
  intro n hn r hr hf
  obtain ⟨Z,e,h⟩ := hN n (by omega)
  have hd : D≤Z := le_of_not_gt fun hv =>
    (Nat.pow_lt_pow_left hv (by omega : 4*k+9≠0)).not_ge (by have := e.max;omega)
  obtain ⟨he,hl⟩ := hD Z hd
  have ha : adequate n Z k u := ⟨hu,he n r hr,(div_le_iff₀ hu).mp hl⟩
  exact ⟨Z,e,h,ha.force e h hf⟩

theorem square_test (hk : 13≤k) :
    ∃ (u : ℝ) (N : ℕ), 0<u ∧ ∀ n≥N, IsSquare (8*n+1) → ¬GoalAt n →
      ∃ Z, Choice n Z k ∧ Season Z k ∧
        (pressureAt n Z k 0 u ∨ pressureAt n Z k (Z^(k+1)) u) := by
  obtain ⟨u,N,hu,h⟩ := class_test (by decide : 1%8=1) hk
  refine ⟨u,N,hu,?_⟩
  rintro n hn ⟨r,hr⟩
  exact h n hn r (by rw [one_mul,pow_two];exact hr)

end
end A262954.LogMean

