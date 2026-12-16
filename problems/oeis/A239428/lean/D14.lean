import D13
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem total (n : ℕ) (D : Finset ℕ) :
    -2*((ordered n).card:ℤ) ≤ ∑ t ∈ D, bend (residual n) t ∧
    ∑ t ∈ D, bend (residual n) t ≤ ((ordered n).card:ℤ) := by
  simp only [bend_sum]
  rw [sum_comm]
  have hl := sum_le_sum (s := ordered n) (fun _ hx => (profile_total hx D).1)
  have hu := sum_le_sum (s := ordered n) (fun _ hx => (profile_total hx D).2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at hl
  rw [sum_const,nsmul_eq_mul,mul_one] at hu
  exact ⟨hl,hu⟩

theorem curvature (n : ℕ) (D : Finset ℕ) :
    ∑ t ∈ D, |bend (residual n) t| ≤ 3*((ordered n).card:ℤ) := by
  let f := bend (residual n)
  let A := D.filter (fun t => 0 ≤ f t)
  let B := D.filter (fun t => ¬0 ≤ f t)
  have ha : ∑ t ∈ A, |f t| = ∑ t ∈ A, f t := by
    apply sum_congr rfl
    exact fun t ht => abs_of_nonneg (mem_filter.mp ht).2
  have hb : ∑ t ∈ B, |f t| = -∑ t ∈ B, f t := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    exact fun t ht => abs_of_neg (lt_of_not_ge (mem_filter.mp ht).2)
  have ht : (∑ t ∈ A, |f t|) + ∑ t ∈ B, |f t| = ∑ t ∈ D, |f t| :=
    sum_filter_add_sum_filter_not D (fun t => 0 ≤ f t) _
  rw [ha,hb] at ht
  unfold f at ht
  linarith only [ht,(total n A).2,(total n B).1]

theorem rare_bends {n : ℕ} (hn : a n ≤ 1) (D : Finset ℕ) :
    ∑ t ∈ D, |bend (residual n) t| ≤ 6 := by
  have ht : ((ordered n).card:ℤ) ≤ 2 := by exact_mod_cast ordered_small hn
  linarith only [ht,curvature n D]

end A239428.Runs
