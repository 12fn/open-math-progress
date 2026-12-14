import Budget
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Spectrum (bits)
variable {P : ℕ → ℝ}

def span (n : ℕ) := 512*bits n
def win (n : ℕ) := max 1 (lenA n/span n)
def repsCount (n : ℕ) := if span n ≤ lenA n then span n else 0
def filtered (n c : ℕ) (P : ℕ → ℝ) :=
  smear (win n) (lenA n) (repsCount n)
    (mask P (kept c n (2*lenA n) (spanT n) (12*bits n) (win n))) 0

theorem win_pos (n : ℕ) : 0<win n := le_max_left 1 _
theorem span_pos (n : ℕ) : 0<span n := Nat.mul_pos (by decide) (Nat.succ_pos _)

theorem win_large (n : ℕ) : n < (8192*bits n*win n)^4 := by
  have hp := win_pos n
  have h₁ : lenA n+1 ≤ span n*(lenA n/span n+1) := Nat.lt_mul_div_succ _ (span_pos n)
  have h₂ : lenA n/span n ≤ win n := le_max_right _ _
  have h₃ := h₁.trans (Nat.mul_le_mul_left (span n) (by omega : lenA n/span n+1 ≤ 2*win n))
  apply (length_upper n).trans_le
  apply Nat.pow_le_pow_left
  apply (Nat.mul_le_mul_left 8 h₃).trans_eq
  unfold span
  ring

theorem filtered_bound (hn : 40000000<n) (hr : blank n (2*lenA n) r)
    (hc : c=1 ∨ c=2) (hP : Poly n (2*lenA n) j u P) (hj : j ≤ bits n) (hf : P r = 0) :
    ‖filtered n c P‖ ≤ u/(↑(8*n+1:ℕ):ℝ) := by
  have hb := mul_le_mul_of_nonneg_left (budget hn) hP.nn
  rw [mul_one_div] at hb
  apply le_trans _ hb
  by_cases h : span n ≤ lenA n
  · have hw := Nat.div_pos h (span_pos n)
    have he : win n = lenA n/span n := max_eq_right hw
    have hv : span n*win n ≤ lenA n := by rw [he,mul_comm]; exact Nat.div_mul_le_self ..
    have h₁ : 8*(j+4*N (12*bits n))*win n ≤ 2*lenA n := by
      have hp : 1≤bits n := Nat.succ_pos _
      have hl : 8*(j+4*N (12*bits n)) ≤ 2*span n := by unfold N span;omega
      apply (Nat.mul_le_mul_right _ hl).trans
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 hv
    rw [filtered,repsCount,if_pos h]
    exact masked_le (box hn) hr hf hP hc (win_pos n) h₁
      (by omega : lenA n + span n*win n ≤ 2*lenA n)
  · have he : win n = 1 := by simp [win,Nat.div_eq_of_lt (lt_of_not_ge h)]
    have hh (i) (hi : i<2*lenA n) :
        ‖mask P (kept c n (2*lenA n) (spanT n) (12*bits n) 1) i‖ ≤
        u*tax (8*n+1) (12*bits n) := by
      have ho := mask_small (box hn) hr hf hP hc hi (12*bits n)
      have h₁ := ribbon (box hn) hi c (12*bits n) 1
      rw [show layer (highBand 1) c n (2*lenA n) (spanT n) (12*bits n) i = 0 by
        simp [layer,chan,Spectrum.tone,narrow],add_zero] at h₁
      rw [mask,h₁] at ho
      exact ho
    rw [filtered,repsCount,if_neg h,he]
    apply (smear_norm hh (by decide : 0<1) (by omega : 0+lenA n+0*1≤2*lenA n)).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hP.nn
    apply le_add_of_nonneg_right
    unfold toll price
    positivity

end
end A262954.Majority
