import Smoothed
import Medium
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

lemma medium_decay {w : ℕ} (hw : 819 ≤ w) :
    (169/168 : ℚ)^w / (8/7 : ℚ)^(w/13) ≤ 31/1000 := by
  have split : w = 13 * (w/13) + w%13 := by omega
  have small : (169/168 : ℚ)^13 / (8/7) ≤ 9452/10000 := by norm_num
  have rem : (169/168 : ℚ)^(w%13) ≤ 1074/1000 := by
    calc
      _ ≤ (169/168 : ℚ)^12 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by norm_num
  calc
    _ = ((169/168 : ℚ)^13 / (8/7))^(w/13) * (169/168 : ℚ)^(w%13) := by
      nth_rw 1 [split]
      rw [pow_add, pow_mul, div_pow ((169/168 : ℚ)^13) _ (w/13)]
      ring
    _ ≤ (9452/10000 : ℚ)^63 * (1074/1000) := by
      apply mul_le_mul _ rem (by positivity) (by positivity)
      exact (pow_le_pow_left₀ (by norm_num) small _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    _ ≤ _ := by norm_num


theorem ratio_medium (ht : ThetaBound) {w n : ℕ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n := by
  have hn : 1000 * 3^750 ≤ n :=
    (show 1000 * 3^750 ≤ 3^757 by decide +kernel).trans
    ((Nat.pow_le_pow_right (by decide) (show 757 ≤ w-1 by omega)).trans low)
  have h₀ : 0 < (n:ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have hn' : (1000:ℚ) * 3^750 ≤ n := by exact_mod_cast hn
  let c := w + w/13
  let k := ((range n).filter Nat.Prime).card
  have cut : (13:ℚ) * c ≤ 14 * (w:ℚ) := by
    exact_mod_cast (show 13*c ≤ 14*w by unfold c; omega)
  have bulk : (k:ℚ) * c ≤ 918/1000 * n * (14/13 : ℚ) := by
    have pc : (k:ℚ) * w ≤ 918/1000 * (n:ℚ) := card_medium ht hw hu low
    linarith only [pc, mul_le_mul_of_nonneg_left cut (Nat.cast_nonneg (α := ℚ) k)]
  have prim := (Nat.cast_le (α := ℚ)).mpr (primes_excess n c (by dsimp [c]; omega))
  rw [Nat.cast_add, Nat.cast_mul] at prim
  have moment := smooth_prefix (c := c) (by omega) hu (by dsimp [c]; omega) high
  have norm : (169/147 : ℚ)^w / (8/7 : ℚ)^c =
      (169/168 : ℚ)^w / (8/7 : ℚ)^(w/13) := by
    unfold c
    rw [pow_add, show (169/147 : ℚ) = 169/168 * (8/7) by norm_num, mul_pow]
    field_simp
  rw [norm] at moment
  have bound := prim.trans (add_le_add bulk
    (moment.trans (mul_le_mul_of_nonneg_left (medium_decay hw) (by positivity))))
  generalize (3:ℚ)^750 = t at hn' bound
  exact_mod_cast (show (257:ℚ) * digitSumPrimesBelow n < 256 * (n:ℚ) by
    linarith only [bound, hn', h₀])

set_option maxRecDepth 5000 in
set_option exponentiation.threshold 2000 in
theorem medium_blocks (ht : ThetaBound) {octave part : ℕ}
    (lo : 3^818 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave := by
  let n := (257+part)*2^octave
  have he : n = (256+part)*2^octave + 2^octave := by unfold n; ring
  have pos : n ≠ 0 := by unfold n; positivity
  have hn : n < 3^1761 := by
    have hh : 2^octave ≤ (256+part)*2^octave := Nat.le_mul_of_pos_left _ (by omega)
    rw [show 1761 = 1760+1 by rfl, pow_succ]
    omega
  have wl : 818 ≤ Nat.log 3 n := (Nat.le_log_iff_pow_le (by decide) pos).mpr lo
  have wh : Nat.log 3 n < 1761 := (Nat.log_lt_iff_lt_pow (by decide) pos).mpr hn
  have ratio := ratio_medium ht (w := Nat.log 3 n + 1) (n := n) (by omega) (by omega)
    (by simpa using Nat.pow_log_le_self 3 pos) (Nat.lt_pow_succ_log_self (by decide) n).le
  have le : 256 * 2^octave ≤ (256+part)*2^octave :=
    Nat.mul_le_mul_right _ (by omega)
  change digitSumPrimesBelow n < _
  omega

