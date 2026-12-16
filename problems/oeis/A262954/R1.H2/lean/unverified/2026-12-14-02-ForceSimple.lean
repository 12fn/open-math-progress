import TwoPrimes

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

def usable (n Z i : ℕ) := (lowerPrimes Z).filter (fun p =>
    p%8=i ∧ ¬p∣8*n+1 ∧ (blocked n p).card=2)

def fullRoots (n Z : ℕ) :=
    ∀ i, i=3 ∨ i=7 → 1/8 ≤ ∑ p∈usable n Z i,(1:ℝ)/p

theorem unused_price (hp : p.Prime) (hr : p%4=3)
    (hb : ¬(¬p∣8*n+1 ∧ (blocked n p).card=2)) :
    1≤ surplus n p := by
  have ht := surplus_at hp n 0
  rw [zero_add,pow_one,if_pos hr,if_pos hr] at ht
  rw [ht]
  split
  · norm_num
  next hm =>
    have hl : ((blocked n p).card:ℝ)≤1 := by
      exact_mod_cast (show (blocked n p).card≤1 by have := SplitSieve.bad_roots hp hr n;omega)
    linarith

theorem survivors8 (n Z : ℕ) (hi : i=3 ∨ i=7) :
    density8 Z i ≤ (∑ p∈usable n Z i,(1:ℝ)/p) + fuel n (lowerPrimes Z) := by
  rw [density8,usable,sum_filter,sum_filter,fuel,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hh := div_nonneg (surplus_nn n p) (Nat.cast_nonneg (α:=ℝ) p)
  by_cases hr : p%8=i
  · rw [if_pos hr]
    split
    · exact le_add_of_nonneg_right hh
    next h =>
      rw [zero_add]
      exact div_le_div_of_nonneg_right (unused_price (mem_filter.mp hp).2
        (by omega) (fun h' => h ⟨hr,h'⟩)) (by positivity)
  rw [if_neg hr,if_neg (fun he => hr he.1),zero_add]
  exact hh

theorem two_simple (e : Choice n Z k) (h : Season Z k) (hl : 40*Eight.limit≤log Z)
    (hu : fuel n (lowerPrimes Z)≤1/100) : fullRoots n Z := by
  have hz : 1<Z := by have := e.lo;omega
  have hp : 0<log Z := by linarith only [h.log_pos]
  have hd := abs_le.mp ((density_diff hz).trans
    (show 4*Eight.limit/log Z≤1/10 by rw [div_le_iff₀ hp];linarith))
  have hs := density_sum h hz
  intro i hi
  have hh := survivors8 n Z hi
  rcases hi with rfl|rfl <;> linarith only [hs,hd,hh,hu]

end
end A262954.LogMean

