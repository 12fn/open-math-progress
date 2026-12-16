import D5
namespace A239428.Triangle
open Finset Lag Edge Scale OMA.S_oeis_a239428
open Triple (order)

theorem surge_variance {h n : ℕ} (hj : surge n h) :
    5*(S h n)^2 + 2*((n:ℤ)+1)*h^2 < 4*((n:ℤ)+1)*U h n := by
  unfold surge at hj
  have hs : 5*T h n + 4*(h:ℤ)^2 < 3*U h n := by linarith only [hj,bound h n]
  linarith only [lower h n,mul_lt_mul_of_pos_left hs (by positivity : 0 < (n:ℤ)+1)]

theorem surge_offset {h n : ℕ} (hj : surge n h) :
    ∃ d ∈ ({h,2*h} : Finset ℕ), 5*T h n + 4*(h:ℤ)^2 < 3*T h (n-d) := by
  unfold surge at hj
  rw [double] at hj
  by_cases ht : 5*T h n + 4*(h:ℤ)^2 < 3*T h (n-h)
  · exact ⟨_,mem_insert_self ..,ht⟩
  exact ⟨2*h,by simp,by linarith⟩

theorem wide_jump {n : ℕ} (hn : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ h ≤ n, 0 < h ∧ surge n h ∧
      5*(S h n)^2 + 2*((n:ℤ)+1)*h^2 < 4*((n:ℤ)+1)*U h n ∧
      (∃ d ∈ ({h,2*h} : Finset ℕ), 5*T h n + 4*(h:ℤ)^2 < 3*T h (n-d)) := by
  obtain ⟨i,hi,hj⟩ := jump hn ha
  have hp : 2^order n ≤ n := Nat.pow_log_le_self 2 (by rintro rfl; simp [order] at hn)
  exact ⟨2^i,(Nat.pow_le_pow_right (by decide) hi).trans hp,by positivity,hj,
    surge_variance hj,surge_offset hj⟩

end A239428.Triangle
