import Rows
import Partial
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

theorem ratio_short {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 818)
    (hn : 3^(w-1) ≤ n) (hi : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n := by
  let k := w/2
  let h := w-k
  have hk : 235 ≤ k := by dsimp [k]; omega
  have kh : k ≤ h := by dsimp [h,k]; omega
  have hh : h ≤ 410 := by dsimp [h,k]; omega
  have h' : h ≤ k+1 := by dsimp [h,k]; omega
  have ew : w = k+h := by dsimp [h,k]; omega
  obtain ⟨M,hM,hN,hm⟩ := rounded (b := 3^k) (t := 3^h) (n := n)
    (by positivity) (by rw [← pow_add, ← ew]; exact hi)
  have hL : 3^(h-1) ≤ M := by
    apply le_of_mul_le_mul_left _ (show 0 < 3^k by positivity)
    rw [← pow_add, show k+(h-1)=w-1 by omega]
    exact hn.trans hM
  have z : 1000 * 3^k ≤ n := by
    have small : 1000 ≤ 3^(h-1) :=
      (show 1000 ≤ 3^7 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    apply le_trans (Nat.mul_le_mul_right _ small)
    rw [← pow_add, show h-1+k = w-1 by omega]
    exact hn
  have rect : (1000:ℝ)*(3^k*M) ≤ 1001*n :=
    by exact_mod_cast (show 1000*(3^k*M) ≤ 1001*n by omega)
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have b := bulk_short A165660Compact.theta_large hw hu hn
  have s := sep_core hM (h+10) (k+13)
  rw [show h+10+(k+13)=w+23 by omega] at s
  have sr := (Nat.cast_le (α := ℝ)).mpr s
  rw [Nat.cast_add, Nat.cast_add _ (∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra (h+10) a)] at sr
  exact_mod_cast (show (257:ℝ) * digitSumPrimesBelow n < 256 * (n:ℝ) by
    linarith only [p,rect,b,sr,rows hk kh h' hh hm,cols hk kh hh hL])

theorem large_ratio {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n := by
  by_cases h : 819 ≤ w
  · exact ratio_medium A165660Compact.theta_large h hu low high
  · exact ratio_short hw (by omega) low high

set_option maxRecDepth 5000 in
set_option exponentiation.threshold 2000 in
theorem upper_blocks {octave part : ℕ}
    (lo : 3^469 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave := by
  let n := (257+part)*2^octave
  have he : n = (256+part)*2^octave + 2^octave := by unfold n; ring
  have pos : n ≠ 0 := by unfold n; positivity
  have hn : n < 3^1761 := by
    have hh : 2^octave ≤ (256+part)*2^octave := Nat.le_mul_of_pos_left _ (by omega)
    rw [show 1761 = 1760+1 by rfl, pow_succ]
    omega
  have wl : 469 ≤ Nat.log 3 n := (Nat.le_log_iff_pow_le (by decide) pos).mpr lo
  have wh : Nat.log 3 n < 1761 := (Nat.log_lt_iff_lt_pow (by decide) pos).mpr hn
  have ratio := large_ratio (w := Nat.log 3 n + 1) (n := n) (by omega) (by omega)
    (by simpa using Nat.pow_log_le_self 3 pos) (Nat.lt_pow_succ_log_self (by decide) n).le
  have le : 256 * 2^octave ≤ (256+part)*2^octave :=
    Nat.mul_le_mul_right _ (by omega)
  change digitSumPrimesBelow n < _
  omega

def Remaining : Prop :=
  ∀ o p : ℕ, 19 ≤ o → o ≤ 735 → p < 256 →
    (o = 735 → p ≤ 68) →
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o

theorem close_remaining (mid : Remaining) : H2 := by
  intro o p ho hp hi
  by_cases low : o ≤ 18
  · exact low_octaves o p ho low hp
  by_cases high : 3^469 ≤ (257+p)*2^o
  · exact upper_blocks high hi
  have upper : o ≤ 735 := by
    by_contra! huge
    exact high ((show 3^469 ≤ 257 * 2^736 by decide +kernel).trans
      (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) huge)))
  apply mid o p (by omega) upper hp
  intro eq
  subst o
  by_contra! h
  exact high ((show 3^469 ≤ 326 * 2^735 by decide +kernel).trans
    (Nat.mul_le_mul_right _ (by omega)))

