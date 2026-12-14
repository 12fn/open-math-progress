import D124
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Edge (Q conv)
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

theorem reflected (n h : ℕ) :
    (∑ x ∈ range (n+1), moving h (x-h)^2) ≤ U h n := by
  let f := fun x => moving h (x-h)^2
  have hh : (∑ x ∈ range h, f x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have he : moving h 0 = 0 := by simp [moving,delay,show Q 0=0 by decide]
    simp only [f,Nat.sub_eq_zero_of_le (mem_range.mp hx).le,he,zero_pow (by decide : 2 ≠ 0)]
  have ht := sum_le_sum_of_subset_of_nonneg (f:=f)
    (range_mono (show n+1 ≤ h+(n+1) by omega)) (fun _ _ _ => sq_nonneg _)
  rw [sum_range_add f h,hh,zero_add] at ht
  simpa only [f,U,Nat.add_sub_cancel_left] using ht

theorem budget (n h : ℕ) : U (2*h) n + energy h n ≤ 4*U h n := by
  have he : U (2*h) n + energy h n =
      2*U h n + 2*(∑ x ∈ range (n+1), moving h (x-h)^2) := by
    unfold U energy
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [windows,H]
    ring
  linarith only [he,reflected n h]

theorem cauchy (n i : ℕ) :
    ((F n (i+1):ℤ)-2*F n i)^2 ≤ energy (2^i) n * U 1 n := by
  have hh : (∑ x ∈ range (n+1), Q (n-x)^2) = U 1 n := by
    simpa [U,moving,delay] using sum_range_reflect (fun x => Q x ^ 2) (n+1)
  rw [← haar_conv,conv,← hh]
  exact sum_mul_sq_le_sq_mul_sq (range (n+1)) (H (2^i)) (fun x => Q (n-x))

end A239428.Point
