import D123
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Edge Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

def H (h x : ℕ) : ℤ := moving h (x-h) - moving h x
def energy (h n : ℕ) : ℤ := ∑ x ∈ range (n+1), (H h x)^2

theorem windows (h x : ℕ) : moving (2*h) x = moving h x + moving h (x-h) := by
  simp only [moving,two_mul,sum_range_add,delay,Nat.sub_sub]

theorem pad (n h : ℕ) : conv (moving h) Q n =
    ∑ z ∈ Icc (n+1-h) n, ((ordered z).card:ℤ) := by
  rw [moving_left]
  simp_rw [Triangle.delayed (show Q 0 = 0 by decide),count_conv]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,ih]
    rcases le_or_gt h n with hh|hh
    · have he : Icc (n+1-(h+1)) n = insert (n-h) (Icc (n+1-h) n) := by
        ext z
        simp only [mem_Icc,mem_insert]
        omega
      rw [he,sum_insert (by simp only [mem_Icc];omega),add_comm]
    · rw [show n+1-(h+1)=n+1-h by omega,show n-h=0 by omega]
      simp [ordered]

theorem haar_conv (n i : ℕ) : conv (H (2^i)) Q n = (F n (i+1):ℤ) - 2*F n i := by
  have he (h) : H h = (moving (2*h) - moving h) - moving h := by
    funext x
    simp only [H,Pi.sub_apply,windows]
    ring
  rw [he,conv_sub,conv_sub,pad,pad]
  simp only [F,pow_succ',Nat.cast_sum]
  ring

end A239428.Point
