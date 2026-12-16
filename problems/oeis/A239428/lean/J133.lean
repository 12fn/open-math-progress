import J132
namespace A239428.Boundary
open OMA.S_oeis_a239428 Finset Center Point Filter
open Triple (order)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r i p H N : ℕ} {U V : ℕ → ℝ} {c : ℝ}

open Real (log)

def error (n : ℕ) (U : ℕ → ℝ) (t : ℕ) := (t:ℝ)-log n^2*U t

theorem linear (n : ℕ) : total n (fun t => t) = pre n := by
  rw [by_parts n (by simp)]
  apply sum_congr rfl
  intro x hx
  have ht := mem_range.mp hx
  have he : (↑(n-x:ℕ):ℝ) - ↑(n-1-x:ℕ) = 1 := by
    rw [show n-1-x = n-x-1 by omega,Nat.cast_sub (by omega : 1 ≤ n-x)]
    push_cast;ring
  rw [he,mul_one]

theorem split_error (n : ℕ) (U : ℕ → ℝ) :
    total n (error n U) = pre n - log n^2*total n U := by
  rw [← linear n]
  simp only [total,error,mul_sub,mul_sum,sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro x hx
  ring

theorem pressure (ha : a n ≤ 1) (h : Minor U) :
    pre n - 2 * log n^2 ≤ total n (error n U) := by
  rw [split_error]
  linarith only [mul_le_mul_of_nonneg_left (limit ha h) (sq_nonneg (log n))]

theorem asymptotic {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ U, Minor U →
      (1-ε)*n ≤ total n (error n U)*log n^2 := by
  have hp := half_pos he
  filter_upwards [Center.lower hp,Center.negligible hp] with n hl hn
  intro ha U hu
  have ht := hl 0 n (Nat.zero_le _) (Nat.le_succ _)
  rw [show pre 0=0 by simp [pre],Nat.cast_zero] at ht
  linarith only [ht,hn,mul_le_mul_of_nonneg_right (pressure ha hu) (sq_nonneg (log n))]

end
end A239428.Boundary
