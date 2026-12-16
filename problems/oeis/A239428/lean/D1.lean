import Finish2
namespace A239428.Triangle
open Finset Lag Edge Scale

def T (h n : ℕ) := conv (moving h) (moving h) n
def U (h n : ℕ) := ∑ j ∈ range (n+1), moving h j ^ 2
def S (h n : ℕ) := ∑ j ∈ range (n+1), moving h j

theorem delayed {f : ℕ → ℤ} (hf : f 0 = 0) (g : ℕ → ℤ) (d n : ℕ) :
    conv (delay d f) g n = conv f g (n-d) := by
  rcases le_total d n with h|h
  · simpa only [Nat.sub_add_cancel h] using conv_delay hf g d (n-d)
  rw [Nat.sub_eq_zero_of_le h]
  have hz : conv f g 0 = 0 := by simp [conv,hf]
  rw [hz]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  simp [delay,show i-d=0 by omega,hf]

theorem table (h n : ℕ) : T h n =
    ∑ i ∈ range h, ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ) := by
  rw [T,moving_left]
  apply sum_congr rfl
  intro i hi
  have hq : Q 0 = 0 := by decide
  rw [delayed hq,conv_comm,moving_left]
  apply sum_congr rfl
  intro j hj
  rw [delayed hq, count_conv]

theorem nonneg (h n : ℕ) : 0 ≤ T h n := by
  rw [table]
  positivity

theorem one (n : ℕ) : T 1 n = (ordered n).card := by simp [table]

theorem double (h n : ℕ) :
    T (2*h) n = T h n + 2*T h (n-h) + T h (n-2*h) := by
  simp only [two_mul,table,sum_range_add,sum_add_distrib]
  have h₁ (i j : ℕ) : n-(h+i)-j = n-h-i-j := by omega
  have h₂ (i j : ℕ) : n-i-(h+j) = n-h-i-j := by omega
  have h₃ (i j : ℕ) : n-h-i-(h+j) = n-(h+h)-i-j := by omega
  simp only [h₁,h₂,h₃]
  ring

end A239428.Triangle
