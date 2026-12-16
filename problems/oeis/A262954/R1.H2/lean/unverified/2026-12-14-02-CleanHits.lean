import CleanLane

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open ArithmeticFunction (sum_eq_iff_sum_mul_moebius_eq moebius abs_moebius_le_one)

theorem hits_split (n b L d : ℕ) :
    (cleanHits n b L d).card= ∑ r∈blocked n d, (keptLane n b L d r).card := by
  have hh (r : ℕ) : keptLane n b L d r =
      (cleanLine n b L).filter (fun i => point n (b+i)%d=r) := by
    ext i
    simp only [keptLane,lane,cleanLine,mem_filter]
    tauto
  have h := sum_fiberwise_eq_sum_filter (cleanLine n b L) (blocked n d)
    (fun i => point n (b+i)%d) (fun _ => (1:ℕ))
  simpa [hh,cleanHits] using h.symm

def driftAt (n b L d : ℕ) : ℝ :=
    (cleanHits n b L d).card - cleanCount n b L * (blocked n d).card/d

theorem drift_bound (hc : d.Coprime (8*n+1)) (b L : ℕ) :
    |driftAt n b L d| ≤ 2*(8*n+1).divisors.card*(blocked n d).card := by
  by_cases ho : d%2=1
  · have he : cleanCount n b L*(blocked n d).card/d =
        ∑ _r∈blocked n d,cleanCount n b L/d := by rw [sum_const,nsmul_eq_mul];ring
    rw [driftAt,he,hits_split,Nat.cast_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (sum_le_sum fun r hr => lane_est ho (mem_range.mp (mem_filter.mp hr).1) hc b L)
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact le_rfl
  simp [driftAt,hits_split,Window.blocked_even ho]

theorem drift_error (n b L X A B Y : ℕ) :
    cleanError n b L X A B Y =
    ∑ d∈Icc 1 X with d.Coprime (8*n+1),
      signOdd d*bend X A B Y d*driftAt n b L d := rfl

end
end A262954.LogMean

