import PE
namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

def band (Q : ℕ) := (Finset.Ioc (31*Q) (41*Q+Q/2)).filter Nat.Prime
def extra (Q : ℕ) : ℕ := ∏ p ∈ band Q, p^(4*Q-144)

theorem beam (p : ℕ) (hp : p ∈ band Q) :
    p.Prime ∧ 31*Q ≤ p ∧ 2*p ≤ 83*Q := by
  obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
  have := Finset.mem_Ioc.mp h
  exact ⟨hp,by omega,by omega⟩

theorem extra_pos (Q : ℕ) : 0 < extra Q :=
  Finset.prod_pos fun p hp => pow_pos (beam p hp).1.pos _

theorem band_log (Q : ℕ) :
    ∑ p ∈ band Q, log (p:ℝ) = θ (↑(41*Q+Q/2) : ℝ) - θ (↑(31*Q) : ℝ) := by
  rw [eq_sub_iff_add_eq,add_comm,band,theta,theta,Nat.floor_natCast,Nat.floor_natCast,
    Finset.sum_filter,Finset.sum_filter,Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive _ (by omega) (by omega)

theorem extra_bound (hq : 800000 ≤ Q) : (2:ℝ)^(17*(Q*Q)) ≤ (extra Q : ℝ) := by
  have e := extra_pos Q
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,extra,Nat.cast_prod,Real.log_prod]
  · simp only [Nat.cast_pow,log_pow,← Finset.mul_sum,band_log]
    have h := mul_le_mul_of_nonneg_left (theta_gap hq) (Nat.cast_nonneg (α:=ℝ) (4*Q-144))
    refine le_trans ?_ h
    rw [Nat.cast_sub (by omega : 144 ≤ 4*Q)]
    push_cast
    have h' : (800000:ℝ) ≤ Q := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (sq_nonneg (Q:ℝ))]
  · intro p hp
    have := (beam p hp).1.pos
    positivity

end
end OMA.A274721.Gap.Primes
