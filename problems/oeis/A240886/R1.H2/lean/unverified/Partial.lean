import Oct18end
import Bridge
import Theta
namespace TernaryBound
open OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

theorem low_octaves (o p : ℕ) (lo : 16 ≤ o) (hi : o ≤ 18) (hp : p < 256) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o := by
  interval_cases o
  · exact octave16 p hp
  · exact octave17 p hp
  · exact octave18 p hp

theorem high_octaves (o p : ℕ) (lo : 3^818 ≤ (257+p)*2^o)
    (hi : (256+p)*2^o < 3^1760) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o :=
  medium_blocks A165660Compact.theta_large lo hi

def Middle : Prop :=
  ∀ o p : ℕ, 19 ≤ o → o ≤ 1288 → p < 256 →
    (o = 1288 → p ≤ 104) →
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o

theorem close (mid : Middle) : H2 := by
  intro o p ho hp hi
  by_cases low : o ≤ 18
  · exact low_octaves o p ho low hp
  by_cases high : 3^818 ≤ (257+p)*2^o
  · exact high_octaves o p high hi
  have upper : o ≤ 1288 := by
    by_contra! huge
    exact high ((show 3^818 ≤ 257 * 2^1289 by decide +kernel).trans
      (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) huge)))
  apply mid o p (by omega) upper hp
  intro eq
  subst o
  by_contra! h
  exact high ((show 3^818 ≤ 362 * 2^1288 by decide +kernel).trans
    (Nat.mul_le_mul_right _ (by omega)))

