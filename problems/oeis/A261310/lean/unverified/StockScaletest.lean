import StockStep
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d m R P k H N J Y n U g : ℕ} {l u : List ℕ} {A S : Finset ℕ}

def guardScale (U : ℕ) := 2^9*U^4
def wideScale (U : ℕ) := (guardScale U)^2
def spanLimit (U n : ℕ) := (wideScale U)^(2^n)

theorem plus_two_pow (hn : 2 ≤ n) : n+2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ];omega

theorem guard_high (hu : 98 ≤ U) : 2^24 ≤ guardScale U :=
  (by decide : 2^24 ≤ 2^9*98^4).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 4))

theorem wide_high (hu : 98 ≤ U) : 2^48 ≤ wideScale U :=
  (by decide : 2^48 ≤ (2^24)^2).trans (Nat.pow_le_pow_left (guard_high hu) 2)

theorem guard_below (hu : 98 ≤ U) (hn : 2 ≤ n) (hm : m ≤ n+5) :
    (guardScale U)^m ≤ spanLimit U n := by
  have := plus_two_pow hn
  have := guard_high hu
  rw [spanLimit,wideScale,←pow_mul]
  apply Nat.pow_le_pow_right <;> omega

theorem wide_below (hu : 98 ≤ U) (hn : 2 ≤ n) (hm : m ≤ n+2) :
    (wideScale U)^m ≤ spanLimit U n := by
  have := wide_high hu
  exact Nat.pow_le_pow_right (by omega) (hm.trans (plus_two_pow hn))

theorem guard_one (hu : 98 ≤ U) : 5*U*(1*U) ≤ guardScale U := by
  have hh := Nat.pow_le_pow_right (show 0<U by omega) (by decide : 2 ≤ 4)
  unfold guardScale
  linarith only [hh,Nat.zero_le (U^2)]

theorem guard_two (hu : 98 ≤ U) : 5*U*(3*U^2) ≤ guardScale U := by
  have hh := Nat.pow_le_pow_right (show 0<U by omega) (by decide : 3 ≤ 4)
  unfold guardScale
  linarith only [hh,Nat.zero_le (U^3)]

theorem wide_three (hu : 98 ≤ U) : 5*U*(11*(3*U^3)) ≤ wideScale U := by
  have hh := Nat.pow_le_pow_right (show 0<U by omega) (by decide : 4 ≤ 8)
  unfold wideScale guardScale
  linarith only [hh,Nat.zero_le (U^4)]

theorem wide_four (hu : 98 ≤ U) : 5*U*(708599*(33*U^4)) ≤ wideScale U := by
  have hh := Nat.mul_le_mul_left (U^5) (Nat.pow_le_pow_left hu 3)
  unfold wideScale guardScale
  linarith only [hh,Nat.zero_le (U^5)]

theorem stock_scale (U : ℕ) :
    5*U*(U * U^2 * (3*U^3) * (33*U^4) * (708599*33*U^5)) ≤ (wideScale U)^2 := by
  unfold wideScale guardScale
  linarith only [Nat.zero_le (U^16)]

end ZeroSpacing.Word

