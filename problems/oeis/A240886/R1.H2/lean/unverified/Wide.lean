import Count
import Wheel
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

theorem ratio_wide (ht : ThetaBound) {w n : ℕ} (hw : 1066 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n := by
  have hn : 1000000 ≤ n := (show 1000000 ≤ 3^13 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (show 13 ≤ w-1 by omega)).trans low)
  have hn' : (1000000:ℚ) ≤ n := by exact_mod_cast hn
  let c := w + w/13
  let k := ((range n).filter Nat.Prime).card
  have cut : (13:ℚ) * c ≤ 14 * (w:ℚ) := by
    exact_mod_cast (show 13*c ≤ 14*w by unfold c; omega)
  have bulk : (k:ℚ) * c ≤ 917/1000 * n * (14/13 : ℚ) := by
    have pc : (k:ℚ) * w ≤ 917/1000 * (n:ℚ) := card_wide ht (by omega) hu low
    linarith only [pc, mul_le_mul_of_nonneg_left cut (Nat.cast_nonneg (α := ℚ) k)]
  have moment := moment_major (w := w) (n := n) (c := c) (by omega)
    (by dsimp [c]; omega) high
  have norm :
      3 / (8/7 : ℚ)^c * ((n+729 : ℚ) / 4 * (169/147 : ℚ)^w) =
      3 * ((n:ℚ)+729) / 4 * ((169/168 : ℚ)^w / (8/7 : ℚ)^(w/13)) := by
    unfold c
    rw [pow_add, show (169/147 : ℚ) = 169/168 * (8/7) by norm_num, mul_pow]
    field_simp
  rw [norm] at moment
  have bound := moment.trans (add_le_add bulk
    (mul_le_mul_of_nonneg_left (decay hw) (by positivity)))
  exact_mod_cast (show (257:ℚ) * digitSumPrimesBelow n < 256 * (n:ℚ) by
    linarith only [bound, hn'])

set_option maxRecDepth 5000 in
set_option exponentiation.threshold 2000 in
theorem large_blocks (ht : ThetaBound) {octave part : ℕ}
    (lo : 3^1065 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave := by
  let n := (257+part)*2^octave
  have he : n = (256+part)*2^octave + 2^octave := by unfold n; ring
  have pos : n ≠ 0 := by unfold n; positivity
  have hn : n < 3^1761 := by
    have hh : 2^octave ≤ (256+part)*2^octave := Nat.le_mul_of_pos_left _ (by omega)
    rw [show 1761 = 1760+1 by rfl, pow_succ]
    omega
  have wl : 1065 ≤ Nat.log 3 n := (Nat.le_log_iff_pow_le (by decide) pos).mpr lo
  have wh : Nat.log 3 n < 1761 := (Nat.log_lt_iff_lt_pow (by decide) pos).mpr hn
  have ratio := ratio_wide ht (w := Nat.log 3 n + 1) (n := n) (by omega) (by omega)
    (by simpa using Nat.pow_log_le_self 3 pos) (Nat.lt_pow_succ_log_self (by decide) n).le
  have le : 256 * 2^octave ≤ (256+part)*2^octave :=
    Nat.mul_le_mul_right _ (by omega)
  change digitSumPrimesBelow n < _
  omega

