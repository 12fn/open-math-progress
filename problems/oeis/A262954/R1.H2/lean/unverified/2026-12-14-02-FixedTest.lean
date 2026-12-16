import FixedGain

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

def fallen (n Z k b : ℕ) :=
    cleanError n b (Z^(k+1)) (origin n Z*Z^40) (origin n Z*Z^32)
        (origin n Z*Z^8) (origin n Z) ≤ -(cleanCount n b (Z^(k+1)) * yieldAt Z k n)

theorem pressed.fallen (h : Season Z k) (e : Choice n Z k) (hn : ¬abnormal Z k n)
    (hb : b≤Z^(k+1)) (hp : pressed n b (Z^(k+1))) : LogMean.fallen n Z k b := by
  have hz := e.pos
  have hk : 12≤k := by have := h.index;omega
  have ht := lt_of_lt_of_le (pow_pos hz 8) (origin_min e hk)
  apply (hp _ _ _ _ (standard ht hz)).trans
  have hi := mul_le_mul_of_nonneg_left (h.revenue e hn)
    (show 0≤cleanCount n b (Z^(k+1)) by unfold cleanCount;positivity)
  linarith only [hi,clean_loss_small e hk hb]

theorem forced_fixed (h : Season Z k) (e : Choice n Z k) (hf : ¬GoalAt n) :
    abnormal Z k n ∨ fallen n Z k 0 ∨ fallen n Z k (Z^(k+1)) := by
  by_cases hn : abnormal Z k n
  · exact .inl hn
  right
  have hh : (4*Z^(k+1))^4≤n := by
    have hi := e.height
    rw [← mul_assoc,show (2:ℕ)*2=4 by decide] at hi
    omega
  exact (forced_clean hf hh).imp (pressed.fallen h e hn (Nat.zero_le _))
    (pressed.fallen h e hn le_rfl)

theorem season_at (k : ℕ) (hk : 13≤k) :
    ∃ N, ∀ n≥N, ∃ Z, Choice n Z k ∧ Season Z k := by
  obtain ⟨N,hN⟩ := Taper.choose k
  let d := max (49+2*SplitSieve.surplus) ((k:ℝ)*(160*12^(2*k+9)+1))
  obtain ⟨B,hb⟩ := exists_nat_gt (exp d)
  refine ⟨N+B^(4*k+9),fun n hn => ?_⟩
  obtain ⟨Z,e⟩ := hN n (by omega)
  have hh := e.max
  have hl : B≤Z := le_of_not_gt fun h =>
    (Nat.pow_lt_pow_left h (show 4*k+9≠0 by omega)).not_ge (by omega)
  have hv : d≤log Z := (le_log_iff_exp_le (by have := e.pos;positivity)).mpr
    (hb.le.trans (Nat.cast_le.mpr hl))
  exact ⟨Z,e,hk,(le_max_left ..).trans hv,(le_max_right ..).trans hv⟩

theorem late_test (hk : 13≤k) :
    ∃ N, ∀ n≥N, ¬GoalAt n → ∃ Z, Choice n Z k ∧ Season Z k ∧
      (abnormal Z k n ∨ fallen n Z k 0 ∨ fallen n Z k (Z^(k+1))) := by
  obtain ⟨N,hN⟩ := season_at k hk
  refine ⟨N,fun n hn hf => ?_⟩
  obtain ⟨Z,e,h⟩ := hN n hn
  exact ⟨Z,e,h,forced_fixed h e hf⟩

end
end A262954.LogMean

