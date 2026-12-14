import ResLower6
namespace FourSquareRefinement.Residue
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M i d : ℕ} {k : Fin 7}

lemma weighted (k : Fin 7) (hn : 4≤N) :
    |total (fun i => log i*ct k i) N|≤9 := by
  have hv : (fun i : ℕ => log i*ct k i)=(fun i => ch k i*ld i) := by
    funext i;unfold ld ct;ring
  rw [hv]
  change |W k ld N|≤9
  have ht := W_tail k ld (by omega : 2≤N)
    (fun i hi => div_nonneg (log_nonneg (by exact_mod_cast (show 1≤ i by omega))) (by positivity))
    (fun _ => ld_decreasing)
  have hh : |W k ld 2|≤1 := by
    rw [W_step _ 1,W_step _ 0,show W k ld 0=0 by simp [W,total]]
    norm_num [ld]
    apply mul_le_one₀ (size _ _).2.2 (abs_nonneg _)
    rw [abs_le];constructor <;> linarith [log_two_lt_d9,log_nonneg (by norm_num : (1:ℝ)≤2)]
  have hi : ld (2+1)≤1 := by
    norm_num [ld];linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  linarith only [hh,ht,hi,abs_sub_abs_le_abs_sub (W k ld N) (W k ld 2)]

lemma ct_mul (k : Fin 7) (i j : ℕ) : ct k (i*j)=ct k i*ct k j := by
  rw [ct,mult,Nat.cast_mul,ct,ct,mul_div_mul_comm]

noncomputable def twist (k : Fin 7) (N : ℕ) := ∑ d∈Icc 1 N, Λ d*ct k d

lemma error (k : Fin 7) (hN : 0<N) (hd : 0<d) :
    |Λ d*ct k d*(val k N-val k (N/d))|≤8*(Λ d/N) := by
  have hp : 0<(d:ℝ) := by positivity
  have hn : 0<(N:ℝ) := by positivity
  have h0 : 0≤Λ d := ArithmeticFunction.vonMangoldt_nonneg
  have ht := cutoff k (Nat.div_le_self N d)
  rw [abs_mul,abs_mul,abs_of_nonneg h0,ct,abs_div,abs_of_pos hp]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (size k d).2.2 hp.le) h0) ht (abs_nonneg _) (by positivity))
  rw [show Λ d*(1/d)*(8/(((N/d:ℕ):ℝ)+1))=8*Λ d/((((N/d:ℕ):ℝ)+1)*d) by rw [← div_div];ring,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hn (by linarith [fl_lt N hd])

end FourSquareRefinement.Residue
