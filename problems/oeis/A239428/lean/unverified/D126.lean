import D125
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

def excess (n i : ℕ) : ℤ := (F n (i+1):ℤ) - 2*F n i

theorem consume (n i : ℕ) :
    (excess n i)^2 + U (2^(i+1)) n * U 1 n ≤ 4 * (U (2^i) n * U 1 n) := by
  have hp : 0 ≤ U 1 n := by unfold U;positivity
  have ht := mul_le_mul_of_nonneg_right (budget n (2^i)) hp
  rw [pow_succ' (2:ℕ)]
  unfold excess
  linarith only [ht,cauchy n i]

structure Surge (n i D : ℕ) : Prop where
  jump : 2*F n i+2*D*2^i < F n (i+1)
  count : D*2^i < n*(losses n i D).card
  loss : (2*(D:ℤ)*2^i)^2 < energy (2^i) n * U 1 n
  cost : (2*(D:ℤ)*2^i)^2 + U (2^(i+1)) n * U 1 n < 4 * (U (2^i) n * U 1 n)

theorem of_jump (hh : 2*F n i+2*D*2^i < F n (i+1)) : Surge n i D := by
  have ht : 2*(F n i:ℤ)+2*D*2^i < (F n (i+1):ℤ) := by exact_mod_cast hh
  have he : (2*(D:ℤ)*2^i)^2 < (excess n i)^2 :=
    pow_lt_pow_left₀ (by unfold excess;linarith) (by positivity) (by decide)
  refine ⟨hh,?_,he.trans_le (cauchy n i),?_⟩
  · linarith only [hh,loss_sum n i D]
  · linarith only [he,consume n i]

theorem spike (ha : a n ≤ 1) (hd : allowed n D) :
    ∃ i ≤ order n, Surge n i D := by
  obtain ⟨i,hi,hh⟩ := additive ha hd
  exact ⟨i,by omega,of_jump hh⟩

end A239428.Point
