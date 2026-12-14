import R3v
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

variable {r : ℕ}

def scale (r : ℕ) := (2*r^151)^4
theorem scale_ge (r : ℕ) : r ≤ scale r :=
  (Nat.le_self_pow (by decide : 151 ≠ 0) r).trans
    ((by omega : r^151 ≤ 2*r^151).trans (Nat.le_self_pow (by decide) _))

theorem scale_exp (hr : 0 < r) :
    Real.exp (3.02*Real.log ↑(r^50:ℕ)) = ↑(r^151:ℕ) := by
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,
    show (3.02:ℝ)*(50*Real.log r) = ((151:ℕ):ℝ)*Real.log r by push_cast; ring,
    Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hr)]

theorem scale_log (r : ℕ) : Real.log (r^305:ℕ) = 6.1*Real.log (r^50:ℕ) := by
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  ring

theorem compare_height {Y : ℕ} (hy : 0 < Y)
    (h : Real.log (8*(n:ℝ)+1) ≤ Real.log ((Y:ℝ)^2)) : 8*n+1 ≤ Y^2 := by
  have hl := (Real.log_le_log_iff (by positivity) (by positivity)).mp h
  exact_mod_cast hl

theorem scale_height (hr : 0 < r) (hz : 2000000*D ≤ Real.log (r^50:ℕ))
    (hn : n < scale (r+1)) : 8*n+1 ≤ (r^305)^2 := by
  have hu : 8*n+1 ≤ 128*(2*r)^604 := by
    have he : scale (r+1) ≤ 16 * (2*r)^604 := by
      apply le_trans (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 151)) 4)
      rw [mul_pow,← pow_mul]
      norm_num
    exact (show ∀ w : ℕ, n < 16*w → 8*n+1 ≤ 128*w by intros; omega) _ (hn.trans_le he)
  have h := aux_log hr hu
  rw [Nat.cast_ofNat] at h
  have ht : Real.log (8*(n:ℝ)+1) ≤ Real.log (((r^305:ℕ):ℝ)^2) := by
    rw [Real.log_pow,Nat.cast_ofNat,scale_log]
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hz ⊢
    linarith only [hz,D_ge,h,Real.log_two_lt_d9,Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<128)]
  exact compare_height (pow_pos hr 305) ht


def minimum := scale ⌈Real.exp (2000000*D)⌉₊

theorem locate (hn : minimum ≤ n) :
    ∃ r : ℕ, 0 < r ∧ 2000000*D ≤ Real.log (r^50:ℕ) ∧ scale r ≤ n ∧ n < scale (r+1) := by
  obtain ⟨r,hr,h,h'⟩ := greedy_step scale scale_ge (i:=⌈Real.exp (2000000*D)⌉₊) hn
  have hp : Real.exp (2000000*D) ≤ r :=
    (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have ht : 0 < (r:ℝ) := (Real.exp_pos _).trans_le hp
  refine ⟨r,by exact_mod_cast ht,?_,h,h'⟩
  apply le_trans _ (Real.log_le_log (Real.exp_pos _) (hp.trans
    (by exact_mod_cast Nat.le_self_pow (by decide : 50 ≠ 0) r)))
  rw [Real.log_exp]

theorem prime_failure (hn : minimum ≤ n) (hf : ¬GoalAt n) :
    ∃ r : ℕ, 0 < r ∧ 2000000*D ≤ Real.log (r^50:ℕ) ∧ scale r ≤ n ∧ n < scale (r+1) ∧
      0.007 * (r^151:ℕ) ≤ excess n (r^50) (r^151) (r^305) * B (r^50) := by
  obtain ⟨r,hr,hz,hl,hu⟩ := locate hn
  exact ⟨r,hr,hz,hl,hu,excess_bound (pow_pos hr 50) hz hl (scale_exp hr).le
    (scale_height hr hz hu) (scale_log _).le hf⟩

end
end SplitSieve

end A262954
