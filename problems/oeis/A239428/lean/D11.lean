import D10
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem past_formula (n d : ℕ) : past n d =
    ∑ i ∈ Icc 1 d, ∑ x ∈ ends (n-i),
      tent (back x) (back (n-i-x)) (d-i) := by
  apply sum_congr rfl
  intro i hi
  have h : i ≠ 0 := by have := mem_Icc.mp hi;omega
  rw [term,sites,if_neg h]
  apply sum_congr rfl
  intro x hx
  exact choices_end (mem_filter.mp hx).2.1

theorem past_le (n d : ℕ) : past n d ≤ Fan.profile n d := by
  rw [past_formula]
  apply sum_le_sum
  intro i hi
  calc
    _ ≤ ∑ _ ∈ ends (n-i), (d+1-i) := by
      apply sum_le_sum
      intro x hx
      have := mem_Icc.mp hi
      unfold tent
      omega
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem choices_step {m x : ℕ} (hx : x ∈ ordered m) (t : ℕ) :
    (choices m (t+1) x).card ≤ (choices m t x).card+1 ∧
    (choices m t x).card ≤ (choices m (t+1) x).card+1 := by
  by_cases he : endsAt x
  · rw [choices_end he,choices_end he]
    unfold tent
    omega
  · have hy := (mem_ordered.mp hx).2
    rw [choices_inner he hy,choices_inner he hy]
    split_ifs <;> omega

theorem alive_step (n d : ℕ) :
    alive n (d+1) ≤ alive n d + (ordered n).card ∧
    alive n d ≤ alive n (d+1) + (ordered n).card := by
  have h := sum_le_sum (s := ordered n) fun _ hx => (choices_step hx d).1
  have h' := sum_le_sum (s := ordered n) fun _ hx => (choices_step hx d).2
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h h'
  exact ⟨h,h'⟩

theorem slopes (n d : ℕ) :
    (ordered (n-(d+1))).card + past n d ≤
      (ordered (n-d)).card + past n (d+1) + (ordered n).card ∧
    (ordered (n-d)).card + past n (d+1) ≤
      (ordered (n-(d+1))).card + past n d + (ordered n).card := by
  have := alive_step n d
  have := partition n d
  have := partition n (d+1)
  omega

end A239428.Runs
