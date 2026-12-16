import RationalMean6
namespace FourSquareRefinement.RationalSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

lemma shift (a : ℕ → ℝ) (N D : ℕ) :
    total (fun i => a (i+D)) N=total a (N+D)-total a D := by
  induction N with
  | zero => simp [total_zero]
  | succ N ih =>
    rw [total_step,ih,Nat.succ_add,total_step a]
    ring

lemma bounded {a : ℕ → ℝ} (ha : ∀ i, |a i|≤1) (N : ℕ) :
    |total a N|≤(N:ℝ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=Icc 1 N) (fun i _ => ha i)

lemma diff_shift {a : ℕ → ℝ} (ha : ∀ i, |a i|≤1) (N D : ℕ) :
    |total a N-total (fun i => a (i+D)) N|≤2*D := by
  rw [shift,add_comm N D,show total a N-(total a (D+N)-total a D)=
    total a D-(total a (D+N)-total a N) by ring,← shift]
  exact (abs_sub _ _).trans ((add_le_add (bounded ha _) (bounded (fun i => ha (i+N)) D)).trans_eq
    (by ring))

variable [Fact p.Prime]

lemma phase_abs (b : Bool) (i : ℕ) : |phase4 b i|≤1 := by
  cases b <;> simp [phase4,chi_abs]

lemma phase_plus (b : Bool) (i q j : ℕ) :
    phase4 b (i+4*q*j)=phase4 b i := by
  unfold phase4 chi
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,show ((4:ℕ):ZMod 4)=0 from ZMod.natCast_self _]
  simp

lemma bounded_probe (b : Bool) (i : ℕ) : |probe p b i|≤1 := by
  rw [probe,ArithmeticFunction.coe_mk,abs_mul]
  exact mul_le_one₀ (phase_abs _ _) (abs_nonneg _) (Moment.abs_le _)

end FourSquareRefinement.RationalSum
