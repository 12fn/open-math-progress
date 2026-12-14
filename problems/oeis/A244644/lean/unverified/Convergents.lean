import Cube
import Prefix

namespace ArchimedesCount
open OMA.S_oeis_a244644

private theorem fraction_den (j h : ℕ) : ((2:ℚ)^j/5^h).den = 5^h := by
  have hh : (0:ℤ) < 5^h := by positivity
  have hc : Nat.Coprime (2^j) (5^h) := ((by decide : Nat.Coprime 2 5).pow_left j).pow_right h
  have hcop : Nat.Coprime ((2:ℤ)^j).natAbs ((5:ℤ)^h).natAbs := by simpa using hc
  have e := Rat.den_div_eq_of_coprime hh hcop
  push_cast at e
  exact_mod_cast e

theorem exceptional_convergent {n : ℕ} (he : a n ≠ K n) :
    ∃ l, (2:ℚ)^((mExp n+2)/3) / 5^(n/3) = (theta (n%3) ((mExp n+2)%3)).convergent l := by
  have hn : 3 ≤ n := by by_contra! h; exact he (small_prefix n (by omega))
  let h := n/3
  let j := (mExp n+2)/3
  let x := (2:ℚ)^j/5^h
  let θ := theta (n%3) ((mExp n+2)%3)
  have ha := exceptional_approx he
  change 0 < (2:ℝ)^j/5^h-θ ∧ (2:ℝ)^j/5^h-θ < 1/((5:ℝ)^h)^4 at ha
  have hx : (x:ℝ) = (2:ℝ)^j/5^h := by simp [x]
  have hd : x.den = 5^h := fraction_den j h
  have hp : (5:ℝ)^1 ≤ 5^h := pow_le_pow_right₀ (by norm_num) (by dsimp [h]; omega)
  apply Real.exists_rat_eq_convergent
  rw [abs_sub_comm, hx,abs_of_pos ha.1,hd,Nat.cast_pow,Nat.cast_ofNat]
  exact ha.2.trans_le (one_div_le_one_div_of_le (by positivity) (by
    have hq : 2 ≤ ((5:ℝ)^h)^2 := by nlinarith [sq_nonneg ((5:ℝ)^h-1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg ((5:ℝ)^h))]))

end ArchimedesCount
