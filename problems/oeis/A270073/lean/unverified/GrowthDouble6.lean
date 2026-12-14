import GrowthIter6
namespace FourSquareRefinement.Growth
open Finset Real Weight Transfer
open scoped ArithmeticFunction
variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable (z : Data X f h r)
include z

lemma Data.iter (hp : 0<A) (ha : A^(2^n)≤X) (hl : 10^6≤log A) :
    (28/25)^n*H h A≤H h (A^(2^n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_mul] at ha
    rw [pow_succ,pow_succ 2,pow_mul]
    have hh : A≤A^(2^n) := Nat.le_self_pow (by positivity) _
    have he := hl.trans (log_le_log (show 0<(A:ℝ) by positivity)
      (show (A:ℝ)≤(A^(2^n):ℕ) by exact_mod_cast hh))
    have ht := ih ((Nat.le_self_pow (by decide : 2≠0) _).trans ha)
    apply le_trans _ (z.dbl (by positivity) ha he)
    linarith only [ht]

lemma Data.factor (hp : 0<L) (hl : 10^6≤log L)
    (hX : (L^8)^(2^24)≤X) : 14*H h (L^8)≤H h X := by
  have he := hl.trans (log_le_log (show 0<(L:ℝ) by positivity)
    (show (L:ℝ)≤(L^8:ℕ) by exact_mod_cast Nat.le_self_pow (by decide : 8≠0) L))
  have hh := z.iter (by positivity) hX he
  have ho := z.toModel.one (show 0<L^8 by positivity)
    ((Nat.le_self_pow (by decide : 2^24≠0) _).trans hX)
  exact (mul_le_mul_of_nonneg_right (by norm_num : (14:ℝ)≤(28/25)^24) (zero_le_one.trans ho)).trans (hh.trans (z.toModel.mono hX le_rfl))

end FourSquareRefinement.Growth
