import AlternatingLog4
namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

lemma coeff_mul (i j : ℕ) : coeff (i*j)=coeff i*coeff j := by
  rw [coeff,chi_mul,Nat.cast_mul,coeff,coeff,mul_div_mul_comm]

lemma error_term (hN : 0<N) (hd : 0<d) :
    |Λ d*coeff d*(partialChi N-partialChi (N/d))|≤Λ d/N := by
  have hp : 0<(d:ℝ) := by positivity
  have hn : 0<(N:ℝ) := by positivity
  have h0 : 0≤Λ d := ArithmeticFunction.vonMangoldt_nonneg
  have ht := tail (Nat.div_le_self N d)
  rw [abs_mul,abs_mul,abs_of_nonneg h0,coeff,abs_div,abs_of_pos hp]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (chi_abs d) hp.le) h0) ht (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_one_div,mul_one_div,div_div]
  exact div_le_div_of_nonneg_left h0 hn (by linarith [fl_lt N hd])

noncomputable def twist (N : ℕ) := ∑ d ∈ Icc 1 N, Λ d*coeff d

lemma error_sum (hN : 0<N) :
    |twist N*partialChi N-total (fun i => log i*coeff i) N|≤6 := by
  unfold twist
  rw [← sum_div coeff coeff_mul,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have he : ∑ d ∈ Icc 1 N, Λ d/N≤6 := by
    rw [← Finset.sum_div]
    exact (div_le_iff₀ (by positivity : 0<(N:ℝ))).mpr (psi_bound N)
  apply le_trans _ he
  apply sum_le_sum
  intro d hd
  rw [← mul_sub]
  exact error_term hN (mem_Icc.mp hd).1

theorem twist_bound (hN : 0<N) : |twist N|≤11 := by
  have hm := abs_le.mp (weighted N)
  have he := abs_le.mp (error_sum hN)
  have hh : |twist N*partialChi N|≤7 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have hl := lower hN
  rw [abs_mul,abs_of_nonneg (show 0≤partialChi N by linarith)] at hh
  nlinarith [abs_nonneg (twist N)]


end FourSquareRefinement.Weight
