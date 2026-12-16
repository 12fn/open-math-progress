import Imem
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma drift_const (R : ℕ) (t : ℝ) :
    drift R (fun _ => t) = (Real.exp t-1)*mass (Nat.primesLE (sizeR R)) := by
  unfold drift mass
  rw [mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

lemma shift_negative {t L M N E : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hn : 0 ≤ M)
    (hM : L-2 ≤ M) (he : E+2 ≤ t^2*L) (h : N < (1-2*t)*L) :
    (Real.exp (-t)-1)*M + E < N*(-t) := by
  have h0 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (x:=-t) (by rwa [abs_neg,abs_of_pos ht]))).2
  have h1 : 0 ≤ t - t^2 := by nlinarith
  have h2 : t - t^2 ≤ 1 := by nlinarith [sq_nonneg t]
  have h3 : Real.exp (-t)-1 ≤ -(t-t^2) := by linarith
  linarith only [mul_le_mul_of_nonneg_right h3 hn,mul_le_mul_of_nonneg_left hM h1,
    h2,he,mul_lt_mul_of_pos_left h ht]

theorem shift_lower {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Regular fun _ p => (1-2*t)*Real.log (Real.log p) ≤ ((p-1).primeFactors.card:ℝ) := by
  refine ⟨_,shiftTail_light (fun _ _ => -t),?_⟩
  filter_upwards [cutoff_size,eventually_ge_atTop 20,log_error (c:=t^2) (by positivity) 2]
    with R hL hr he p hp hs Y hY hy hout
  obtain ⟨hL,hL'⟩ := hL p hs
  have hL0 := (Nat.cast_nonneg _).trans hL
  by_contra! h
  have h1 : ((shiftFactors (levelR R) p).card:ℝ) < (1-2*t)*Real.log (Real.log p) :=
    lt_of_le_of_lt (Nat.cast_le.mpr (card_filter_le ..)) h
  have h2 : ((shiftFactors (levelR R) p).card:ℝ) ≤ 5*R := by nlinarith
  have h3 : (shiftFactors (levelR R) p).card ≤ 5*R := by exact_mod_cast h2
  have h4 := shift_range hp hr ((scale_lt hs (by omega)).le.trans hY) h3
  apply hout
  refine mem_biUnion.mpr ⟨shiftPart (levelR R) p,mem_filter.mpr
    ⟨h4,shift_sq _ _,?_⟩,shift_mem hp (by omega) (scale_prime hs (by omega))⟩
  rw [drift_const,shift_primes,sum_const,nsmul_eq_mul]
  exact shift_negative ht ht1 (mass_nonneg _) (mass_compare (by omega) hs).2.1
    (he.trans (mul_le_mul_of_nonneg_left hL (sq_nonneg t))) h1
#print axioms shift_lower

end OMA.A277312
