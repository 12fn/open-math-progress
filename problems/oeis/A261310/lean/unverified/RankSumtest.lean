import RankWeights
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Profile

variable {S : Finset ℕ} {x : ℕ → ℕ} {H t : ℕ}

def deposit (S : Finset ℕ) (x : ℕ → ℕ) (t : ℕ) :=
  ∑ i ∈ S, price (max t (x i)) * (1 / (x i:ℚ))

def dues (S : Finset ℕ) (x : ℕ → ℕ) (t : ℕ) :=
  ∑ i ∈ S with x i ≤ t, (1 / (x i:ℚ))

theorem deposit_step (S : Finset ℕ) (x : ℕ → ℕ) (t : ℕ) :
    deposit S x t - deposit S x (t+1) = (price t - price (t+1))*dues S x t := by
  rw [deposit,deposit,←sum_sub_distrib,dues,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hh : x i ≤ t
  · rw [if_pos hh,max_eq_left hh,max_eq_left (by omega : x i ≤ t+1),sub_mul]
  · rw [if_neg hh,max_eq_right (by omega : t ≤ x i),max_eq_right (by omega : t+1 ≤ x i)]
    ring

theorem deposit_end (hu : ∀ i ∈ S, x i ≤ H) :
    deposit S x H = price H * dues S x H := by
  rw [deposit,dues,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [max_eq_left (hu i hi),if_pos (hu i hi)]

theorem deposit_le (hu : ∀ i ∈ S, x i ≤ H)
    (hb : ∀ t, 46 ≤ t → t ≤ H → dues S x t ≤ cap t)
    (hl : 46 ≤ t) (ht : t ≤ H) : deposit S x t ≤ ceiling t := by
  induction ht using Nat.decreasingInduction with
  | self =>
    rw [deposit_end hu]
    exact (mul_le_mul_of_nonneg_left (hb H hl le_rfl)
      (mul_nonneg (by positivity) (scale_pos H).le)).trans (ceiling_end hl)
  | of_succ t ht ih =>
    have hh := mul_le_mul_of_nonneg_left (hb t hl ht.le) (sub_nonneg.mpr (price_anti hl))
    linarith only [hh,deposit_step S x t,ceiling_next hl,ih (by omega)]


theorem scaled_sum {P : ℕ} (hp : 0 < P) (ht : 46 ≤ H)
    (hl : ∀ i ∈ S, 46 ≤ x i) (hu : ∀ i ∈ S, x i ≤ H)
    (hg : ∀ i ∈ S, (g i : ℚ) ≤ P * scale (x i))
    (hb : ∀ t, 46 ≤ t → t ≤ H → dues S x t ≤ cap t) :
    100 * (∑ i ∈ S, g i) < 98 * P := by
  have hx : ∑ i ∈ S, (g i : ℚ) ≤ (P:ℚ)*deposit S x 46 := by
    rw [deposit,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [max_eq_right (hl i hi),price,mul_comm (x i:ℚ),mul_assoc (scale _)]
    have hv : 0 < (x i:ℚ) := by exact_mod_cast (show 0 < x i by have := hl i hi;omega)
    rw [mul_one_div_cancel hv.ne',mul_one]
    exact hg i hi
  have hh := (deposit_le hu hb le_rfl ht).trans_lt ceiling_start
  have hv := hx.trans_lt (mul_lt_mul_of_pos_left hh (by exact_mod_cast hp))
  exact_mod_cast (show (100:ℚ)*(∑ i ∈ S,(g i:ℚ)) < 98*P by linarith)

end ZeroSpacing.Profile
#check Nat.decreasingInduction
