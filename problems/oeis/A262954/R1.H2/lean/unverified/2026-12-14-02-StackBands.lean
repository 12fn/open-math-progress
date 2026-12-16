import PrimeLift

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

inductive Layers (n Z K : ℕ) : ℕ → ℕ → ℝ → Prop
  | nil : Layers n Z K 0 0 1
  | extend {i j a b : ℕ} {u : ℝ} (prev : Layers n Z K i j u) (ha : 0<a)
      (hb : b+j+16≤K) :
      Layers n Z K (a+i) (b+j) (fuel n (cloud Z a b)/(4*K)*u)

theorem fuel_nn (n : ℕ) (S : Finset ℕ) : 0≤fuel n S := by
  unfold fuel
  exact sum_nonneg fun _ _ => div_nonneg (surplus_nn _ _) (by positivity)

theorem Layers.lower (hz : 1<Z) (hk : 0<K) (h : Layers n Z K i j u) :
    u*reserve n (Z^16) ≤ bulk (unram n) (Z^i) (Z^(j+16)) := by
  induction h with
  | nil => rw [pow_zero,one_mul];exact le_rfl
  | @extend i j a b u prev ha hb ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih (fuel_nn n (cloud Z a b))
    have ht := mass_shift hz ha (by omega : b+(j+16)≤K) n i
    rw [← add_assoc b j 16] at ht
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,
      mul_comm _ (4*(K:ℝ))]
    exact h₁.trans ht

theorem Layers.repeat (ha : 0<a) (hb : b*r+16≤K) (n Z : ℕ) :
    Layers n Z K (a*r) (b*r) ((fuel n (cloud Z a b)/(4*K))^r) := by
  induction r with
  | zero => rw [mul_zero,mul_zero,pow_zero];exact Layers.nil
  | succ r ih =>
    rw [Nat.mul_succ] at hb
    rw [Nat.mul_succ,Nat.mul_succ,add_comm _ a,add_comm _ b,pow_succ']
    exact (ih (by omega)).extend ha (by omega)

theorem bulk_expand (hl : A≤C) (hu : D≤B) (n : ℕ) :
    bulk (unram n) C D ≤ bulk (unram n) A B := by
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc hl hu)
  exact fun _ _ _ => div_nonneg (unram_nn n _) (by positivity)

end
end A262954.LogMean

