import NewtonG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

lemma choose_three (a : ℕ) :
    (a.choose 3 : K) = a * (a-1 : K) * (a-2) / 6 := by
  by_cases h : 2 ≤ a
  · have ha := congrArg (fun i : ℕ => (i : K)) (Nat.choose_succ_right_eq a 2)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_choose_two] at ha
    norm_num at ha
    linear_combination ha / 3
  · interval_cases a <;> norm_num [Nat.choose]

lemma first_poly (a : ℕ) (w : K) :
    aeval w (gen ({a,1,1} : Multiset ℕ).sum (counts {a,1,1})) =
      1+(3*a+1)*w+(a : K)^2*w^2 := by
  rw [show ({a,1,1} : Multiset ℕ) = a ::ₘ {1,1} from rfl,head_formula]
  have h0 : ladder {1,1} 0 = 1 := by decide
  have h1 : ladder {1,1} 1 = 3 := by decide
  have h2 : ladder {1,1} 2 = 2 := by decide
  rw [show ({1,1} : Multiset ℕ).sum = 2 by decide]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,h2,
    Nat.choose_one_right,Nat.choose_zero_right,map_add,map_zero,map_mul, map_pow,
    map_sub, map_one, aeval_X, aeval_C,algebraMap_int_eq, Int.coe_castRingHom,
    Int.cast_natCast, Nat.cast_choose_two, Nat.cast_add]
  norm_num
  ring


lemma second_poly (b : ℕ) (w : K) :
    aeval w (gen ({b,3} : Multiset ℕ).sum (counts {b,3})) =
      1+3*b*w+3*b*((b : K)-1)/2*w^2 + (b : K)*(b-1)*(b-2)/6*w^3 := by
  rw [show ({b,3} : Multiset ℕ) = b ::ₘ {3} from rfl,head_formula]
  have h0 : ladder {3} 0 = 1 := by decide
  have h1 : ladder {3} 1 = 3 := by decide
  have h2 : ladder {3} 2 = 3 := by decide
  have h3 : ladder {3} 3 = 1 := by decide
  rw [Multiset.sum_singleton]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,h2,h3,
    Nat.choose_one_right,Nat.choose_zero_right,map_add,map_zero,map_mul, map_pow,
    map_sub, map_one, aeval_X, aeval_C,algebraMap_int_eq, Int.coe_castRingHom,
    Int.cast_natCast, Nat.cast_choose_two, choose_three, Nat.cast_add]
  norm_num
  ring

lemma fourth_poly (b : ℕ) (hb : 4 ≤ b) (hb' : b ≤ 6) (w : ℝ) :
    aeval w (gen ({b,4} : Multiset ℕ).sum (counts {b,4})) =
      1+4*b*w+3*b*((b : ℝ)-1)*w^2 + 2*b*(b-1)*(b-2)/3*w^3 +
      (b : ℝ)*(b-1)*(b-2)*(b-3)/24*w^4 := by
  rw [show ({b,4} : Multiset ℕ) = b ::ₘ {4} from rfl,head_formula]
  have h0 : ladder {4} 0 = 1 := by decide
  have h1 : ladder {4} 1 = 4 := by decide
  have h2 : ladder {4} 2 = 6 := by decide
  have h3 : ladder {4} 3 = 4 := by decide
  have h4 : ladder {4} 4 = 1 := by decide
  rw [Multiset.sum_singleton]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,h2,h3,h4,
    Nat.choose_one_right,Nat.choose_zero_right,map_add,map_zero,map_mul, map_pow,
    map_sub, map_one, aeval_X, aeval_C,algebraMap_int_eq, Int.coe_castRingHom,
    Int.cast_natCast]
  interval_cases b <;> norm_num [Nat.choose] <;> ring

end
end Granvik
