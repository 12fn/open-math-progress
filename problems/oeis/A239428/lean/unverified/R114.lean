import R113
namespace A239428.Scale
open Edge Lag Finset

def moving (h x : ℕ) : ℤ := ∑ i ∈ range h, delay i Q x

theorem moving_left (h n : ℕ) (f : ℕ → ℤ) :
    conv (moving h) f n = ∑ i ∈ range h, conv (delay i Q) f n := by
  simp only [conv,moving,sum_mul]
  rw [sum_comm]

theorem moving_square {h n : ℕ} (hn : 2*h ≤ n) :
    conv (moving h) (moving h) n =
    ∑ i ∈ range h, ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ) := by
  rw [moving_left]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [conv_comm,moving_left]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hq : Q 0 = 0 := by decide
  rw [← count_conv,← conv_delay hq Q i,show n-i-j+i=n-j by omega,conv_comm (delay i Q) Q,
    ← conv_delay hq (delay i Q) j,show n-j+j=n by omega]

theorem moving_bound {h n : ℕ} (hn : 2*h ≤ n) :
    2*(∑ j ∈ range (n+1), moving h j)^2 ≤
    ((n:ℤ)+1)*((∑ j ∈ range (n+1), (moving h j)^2) +
      ∑ i ∈ range h, ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ)) := by
  rw [← moving_square hn]
  exact reflection_bound _ _

end A239428.Scale
