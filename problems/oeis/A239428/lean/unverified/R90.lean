import R89
namespace A239428.Fan
open A239428.Ramp
open Finset

theorem hinge {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (i : ℕ) :
    (c-a)*(b+1-i) ≤ (c-b)*(a+1-i) + (b-a)*(c+1-i) := by
  by_cases h : i ≤ b+1
  · have h₁ : (c-b)*(b+1-i) ≤ (c-b)*(a+1-i+(b-a)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h₂ : (b-a)*((b+1-i)+(c-b)) = (b-a)*(c+1-i) := by congr 1; omega
    rw [show c-a=(c-b)+(b-a) by omega]
    linarith only [h₁,h₂]
  · rw [Nat.sub_eq_zero_of_le (by omega : b+1 ≤ i),mul_zero]
    exact Nat.zero_le _

theorem padded (n : ℕ) {d c : ℕ} (hd : d ≤ c) :
    profile n d = ∑ i ∈ Icc 1 c, (d+1-i)*(ends (n-i)).card := by
  apply sum_subset (Icc_subset_Icc_right hd)
  intro i hi hi'
  have := mem_Icc.mp hi
  rw [mem_Icc] at hi'
  rw [Nat.sub_eq_zero_of_le (by omega : d+1 ≤ i),zero_mul]

theorem convex (n : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (c-a)*profile n b ≤ (c-b)*profile n a + (b-a)*profile n c := by
  rw [padded n hbc,padded n (hab.trans hbc),padded n (le_refl c),
    mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [← mul_assoc,← add_mul]
  exact Nat.mul_le_mul_right _ (hinge hab hbc i)

theorem convex_real (n : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((c:ℝ)-a)*profile n b ≤ ((c:ℝ)-b)*profile n a + ((b:ℝ)-a)*profile n c := by
  have ht := Nat.cast_le (α := ℝ) |>.mpr (convex n hab hbc)
  rwa [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hab,
    Nat.cast_sub hbc,Nat.cast_sub (hab.trans hbc)] at ht
end A239428.Fan
