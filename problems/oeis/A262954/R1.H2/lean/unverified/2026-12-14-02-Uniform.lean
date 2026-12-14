import ScaleM
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Spectrum (bits)
def steps (n : ℕ) := 216*bits n
def width (n : ℕ) := max 1 (lenA n/steps n)
def count (n : ℕ) := if steps n ≤ lenA n then steps n else 0
def probe (n c : ℕ) := test c n (2*lenA n) (spanT n) (6*bits n) (width n) (lenA n) (count n)

theorem width_pos (n : ℕ) : 0<width n := le_max_left 1 (lenA n/steps n)
theorem steps_pos (n : ℕ) : 0<steps n := Nat.mul_pos (by decide) (Nat.succ_pos _)

theorem width_large (n : ℕ) : n < (3456*bits n*width n)^4 := by
  have hp := width_pos n
  have h₁ : lenA n+1 ≤ steps n*(lenA n/steps n+1) := Nat.lt_mul_div_succ _ (steps_pos n)
  have h₂ : lenA n/steps n ≤ width n := le_max_right _ _
  have h₃ := h₁.trans (Nat.mul_le_mul_left (steps n) (by omega : lenA n/steps n+1 ≤ 2*width n))
  apply (length_upper n).trans_le
  apply Nat.pow_le_pow_left
  apply (Nat.mul_le_mul_left 8 h₃).trans_eq
  unfold steps
  ring

theorem narrow (d : ℕ) : highBand 1 d = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro h hh
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hh
  apply hb
  refine mem_filter.mpr ⟨ha,?_⟩
  have ht := mem_range.mp (mem_erase.mp ha).2
  rw [Int.bmod_def,Int.emod_eq_of_lt (by omega) (by exact_mod_cast ht)]
  split <;> omega

theorem unsmoothed (hc : c=1 ∨ c=2) (hf : ¬GoalAt n) (g : Box n H T) (ha : A≤H) :
    test c n H T m 1 A 0 ≤ 8+A*tax (8*n+1) m := by
  have hh := observed (m:=m) (q:=0) hc hf g (by decide : 0<1) (by simpa using ha : A+0*1≤H)
  have he (i) (hi : i<H) : signal c n T m i = kept c n H T m 1 i := by
    rw [ribbon g hi c m 1]
    simp [layer,chan,Spectrum.tone,narrow]
  rw [smear_congr he (by omega : 0+A+0*1≤H)] at hh
  exact hh

theorem both (hn : 40000000<n) (hf : ¬GoalAt n) (hc : c=1 ∨ c=2) :
    probe n c ≤ 10 := by
  by_cases h : steps n ≤ lenA n
  · have hw := Nat.div_pos h (steps_pos n)
    have he : width n = lenA n/steps n := max_eq_right hw
    have hv : steps n*width n ≤ lenA n := by rw [he,mul_comm]; exact Nat.div_mul_le_self .. 
    have h₁ : 8*(4*N (6*bits n))*width n ≤ 2*lenA n := by
      have hp : 1≤bits n := Nat.succ_pos _
      have hl : 8*(4*N (6*bits n)) ≤ 2*steps n := by unfold N steps;omega
      apply (Nat.mul_le_mul_right _ hl).trans
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 hv
    have hh := required hc hf (box hn) (width_pos n) h₁
      (by omega : lenA n + steps n*width n ≤ 2*lenA n)
    rw [probe,count,if_pos h]
    unfold steps at *
    linarith only [hh,tax_le n,toll_le hn]
  · have he : width n = 1 := by simp [width,Nat.div_eq_of_lt (lt_of_not_ge h)]
    rw [probe,count,if_neg h,he]
    exact (unsmoothed hc hf (box hn) (by omega)).trans (by linarith only [tax_le n])

end
end A262954.Majority
