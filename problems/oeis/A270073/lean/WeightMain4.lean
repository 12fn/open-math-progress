import LogSum4
namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

lemma fl_lt (N : ℕ) (hd : 0<d) :
    (N:ℝ)<((N/d:ℕ)+1:ℝ)*d := by
  exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N/d))

lemma round_bound (N : ℕ) (hd : 0<d) :
    Λ d*((N/d:ℕ):ℝ) ≤ (N:ℝ)*(Λ d/d) ∧
      (N:ℝ)*(Λ d/d) ≤ Λ d*((N/d:ℕ):ℝ)+Λ d := by
  have hp : 0<(d:ℝ) := by positivity
  have hl : ((N/d:ℕ):ℝ)*d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have hq : 0≤Λ d := ArithmeticFunction.vonMangoldt_nonneg
  rw [← mul_div_assoc]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith [mul_le_mul_of_nonneg_left hl hq]),
    (div_le_iff₀ hp).mpr (by linarith [mul_le_mul_of_nonneg_left (fl_lt N hd).le hq])⟩

noncomputable def mass (N : ℕ) := ∑ d ∈ Icc 1 N, Λ d/d

theorem mass_estimate (hN : 0<N) : log N-1≤ mass N ∧ mass N≤log N+6 := by
  have hpos : 0<(N:ℝ) := by positivity
  have hu : ∀ d ∈ Icc 1 N, Λ d*((N/d:ℕ):ℝ)≤(N:ℝ)*(Λ d/d) :=
    fun d h => (round_bound N (mem_Icc.mp h).1).1
  have hv : ∀ d ∈ Icc 1 N, (N:ℝ)*(Λ d/d)≤Λ d*((N/d:ℕ):ℝ)+Λ d :=
    fun d h => (round_bound N (mem_Icc.mp h).1).2
  have ha := sum_le_sum hu
  have hb := sum_le_sum hv
  rw [log_count,← mul_sum] at ha
  rw [← mul_sum,sum_add_distrib,log_count] at hb
  unfold mass
  constructor <;> apply le_of_mul_le_mul_left _ hpos
  · linarith only [(log_sums N).1,ha]
  linarith only [(log_sums N).2,hb,psi_bound N]


end FourSquareRefinement.Weight
