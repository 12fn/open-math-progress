import Stock
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

open ArithmeticFunction (cardFactors cardFactors_apply cardFactors_apply_prime_pow)

theorem prime_small (hp : p.Prime) (n k : ℕ) :
    |stepB n (p^(k+1))| ≤ 8/(p:ℝ) := by
  by_cases h₂ : p=2
  · subst p
    have hh := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : k+1≠0))
    norm_num [stepB,Local.b,hh]
  have h : ((|Local.b n (p^(k+1))|:ℚ):ℝ) ≤ ((8/(p:ℚ)^(0+1):ℚ):ℝ) :=
    Rat.cast_le.mpr (b_bound hp h₂ n (by omega))
  simpa [stepB] using h

def liftMass (n d : ℕ) := (2:ℝ)^cardFactors d * |stepB n d|

theorem liftMass_le (n d : ℕ) : |stepB n d| ≤ liftMass n d :=
  le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))

theorem liftMass_as (n d : ℕ) :
    (heavy (primitiveWeight n) d:ℝ) = liftMass n d := by
  simp [heavy,primitiveWeight,liftMass,stepB]

theorem liftMass_prime (hp : p.Prime) (n : ℕ) :
    ∑ i ∈ range (4+1), liftMass n (p^i) ≤ 1+240/(p:ℝ) := by
  have he : liftMass n (p^0)=1 := by simp [liftMass,stepB,cardFactors_apply]
  rw [sum_range_succ',he]
  apply le_trans (b:=(∑ k ∈ range 4, (2:ℝ)^(k+1)*(8/p:ℝ))+1)
  · apply add_le_add_left
    refine sum_le_sum fun k _ => ?_
    rw [liftMass,cardFactors_apply_prime_pow hp]
    exact mul_le_mul_of_nonneg_left (prime_small hp n k) (by positivity)
  norm_num [sum_range_succ];ring_nf
  <;> exact le_rfl

def reserve (Y : ℕ) := (rev (∏ p ∈ allP Y,p))^240
theorem reserve_nn (Y : ℕ) : 0≤reserve Y := by unfold reserve; positivity

theorem rev_prod {S : Finset ℕ} (hs : ∀ p ∈ S,p.Prime) :
    rev (∏ p ∈ S,p) = ∏ p ∈ S,rev p := by
  induction S using Finset.induction_on with
  | empty => simp [rev]
  | @insert p S h ih =>
    have hp := hs p (mem_insert_self ..)
    have ht : ∀ q ∈ S, q.Prime := fun q h => hs _ (mem_insert_of_mem h)
    have hc : p.Coprime (∏ q ∈ S,q) := by
      apply Nat.Coprime.prod_right
      exact fun q hq => (Nat.coprime_primes hp (ht q hq)).mpr (by rintro rfl;contradiction)
    rw [prod_insert h,prod_insert h,rev_mul hc,ih ht]

theorem liftMass_sum (n Y : ℕ) :
    ∑ t ∈ (stock Y).divisors, liftMass n t ≤ reserve Y := by
  have hp (p) (h : p ∈ allP Y) := (mem_allP.mp h).1
  have he := congrArg (fun x : ℚ => (x:ℝ)) (sum_heavy hp (fun _ => 4) (primitiveWeight n))
  push_cast at he
  simp_rw [liftMass_as] at he
  rw [stock,he,reserve,rev_prod hp,← prod_pow]
  refine prod_le_prod (fun p _ => sum_nonneg fun i _ => by unfold liftMass;positivity) ?_
  intro p h
  have hr : 1+1/(p:ℝ) ≤ rev p := by simpa using rev_low (hp p h) (show 0<1 by decide)
  apply (liftMass_prime (hp p h) n).trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hr 240)
  have hv := one_add_mul_le_pow (show (-2:ℝ)≤1/p by linarith [show (0:ℝ)≤1/p by positivity]) 240
  norm_num at hv
  simpa [div_eq_mul_inv] using hv

end
end A262954.Window
