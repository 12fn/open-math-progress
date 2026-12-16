import Exact
import ShortCount
import Smoothed
namespace TernaryBound
open Finset OMA.S_oeis_a240886

lemma rows {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h) (hk' : h ≤ k+1)
    (hh : h ≤ 410) (hm : M ≤ 3^h) :
    ((∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra (h+10) a : ℕ):ℝ)
      ≤ 0.0138*(3:ℝ)^k*M := by
  have ko : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ratio : (1000:ℝ)*h ≤ 1005*k := by
    exact_mod_cast (show 1000*h ≤ 1005*k by omega)
  have e := mean_high (w := h) (by omega) hh hm
  have es : (∑ i ∈ range M, (digitExtra (h+10) i:ℝ)) ≤ 0.00684*k*M := by
    linarith only [e,mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg (α := ℝ) M),
      mul_nonneg ko.le (Nat.cast_nonneg (α := ℝ) M)]
  push_cast
  apply le_of_mul_le_mul_right _ ko
  rw [sum_mul]
  calc
    _ ≤ ∑ a ∈ range M, 2.01*(3:ℝ)^k*digitExtra (h+10) a := by
      refine sum_le_sum fun a _ => ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (row_bound (by omega) (by omega) a) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left es (by positivity : 0 ≤ (3:ℝ)^k),
        show 0 ≤ (3:ℝ)^k*k*M by positivity]

lemma cols {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h)
    (hh : h ≤ 410) (hm : 3^(h-1) ≤ M) :
    ((∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra (k+13) j : ℕ):ℝ)
      ≤ 0.0151*(3:ℝ)^k*M := by
  have ho : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have e := mean_low hk (by omega : k ≤ 410)
  have es : (∑ i ∈ range (3^k), (digitExtra (k+13) i:ℝ)) ≤ 0.005*h*(3:ℝ)^k :=
    e.trans (by gcongr)
  push_cast
  apply le_of_mul_le_mul_right _ ho
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ range (3^k), 3.01*(M:ℝ)*digitExtra (k+13) j := by
      refine sum_le_sum fun j _ => ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (col_bound (by omega) (by omega) (by omega) hm j)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left es (Nat.cast_nonneg (α := ℝ) M),
        show 0 ≤ (3:ℝ)^k*h*M by positivity]

lemma bulk_short (ht : ThetaBound) {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 818)
    (hn : 3^(w-1) ≤ n) :
    ((((range n).filter Nat.Prime).card * (w+23) : ℕ) : ℝ) ≤ 0.966 * n := by
  let p := ((range n).filter Nat.Prime).card
  have e : (p:ℚ)*w ≤ 920/1000*n := card_short ht hw (by omega) hn
  have c : 1000*(p*w) ≤ 920*n := by
    exact_mod_cast (show (1000:ℚ)*(p*w) ≤ 920*n by linarith only [e])
  have d : 1000*(p*(w+23)) ≤ 966*n := by
    have := Nat.mul_le_mul_left p hw
    linarith
  have r : (1000:ℝ)*(p*((w:ℝ)+23)) ≤ 966*n := by exact_mod_cast d
  change ((p*(w+23):ℕ):ℝ) ≤ _
  push_cast
  linarith only [r]

