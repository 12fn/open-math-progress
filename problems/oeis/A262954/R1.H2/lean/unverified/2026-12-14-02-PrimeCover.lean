import GroupCost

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

def lowerPrimes (Z : ℕ) := (Ioc Z (Z^7)).filter Nat.Prime

def packetPrimes (Z k r : ℕ) :=
    (lowerPrimes Z).filter (fun p => Z^(2*k-7)≤p^r ∧ p^r≤Z^(2*k))

theorem lower_covered (hz : 1<Z) (hk : 13≤k) (hp : p∈lowerPrimes Z) :
    ∃ i∈range (2*k), p∈packetPrimes Z k (i+1) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  have he : ∃ r, Z^(2*k-7)≤p^r :=
    ⟨2*k-7,Nat.pow_le_pow_left hl.le _⟩
  have hh := Nat.find_spec he
  have hm := Nat.find_min' he (Nat.pow_le_pow_left hl.le (2*k-7))
  cases hv : Nat.find he with
  | zero =>
    rw [hv,pow_zero] at hh
    exact False.elim ((one_lt_pow₀ hz (by omega : 2*k-7≠0)).not_ge hh)
  | succ i =>
    have ht := lt_of_not_ge (Nat.find_min he (show i<Nat.find he by omega))
    rw [hv] at hh
    refine ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨hp,hh,?_⟩⟩
    rw [pow_succ]
    apply (Nat.mul_le_mul ht.le hu).trans
    rw [← pow_add,show 2*k-7+7=2*k by omega]

theorem lower_fuel (hz : 1<Z) (hk : 13≤k) (n : ℕ) :
    fuel n (lowerPrimes Z) ≤ ∑ i∈range (2*k),fuel n (packetPrimes Z k (i+1)) := by
  have ht (i : ℕ) : fuel n (packetPrimes Z k (i+1)) =
      ∑ p∈lowerPrimes Z, if p∈packetPrimes Z k (i+1) then surplus n p/p else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show packetPrimes Z k (i+1) ⊆ lowerPrimes Z from filter_subset ..)]
    rfl
  rw [sum_congr rfl (fun i _ => ht i),sum_comm]
  apply sum_le_sum
  intro p hp
  obtain ⟨i,hi,he⟩ := lower_covered hz hk hp
  have hn := div_nonneg (surplus_nn n p) (Nat.cast_nonneg (α:=ℝ) p)
  apply le_trans _ (single_le_sum (f:=fun j => if p∈packetPrimes Z k (j+1)
    then surplus n p/p else 0) (fun _ _ => by split <;> first | exact hn | exact le_rfl) hi)
  rw [if_pos he]

end
end A262954.LogMean

