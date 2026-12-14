import Alternating4
namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

lemma chi_one : chi 1=1 := by
  unfold chi
  rw [Nat.cast_one,map_one,Int.cast_one]

lemma chi_two : chi 2=0 := by
  unfold chi
  rw [show ZMod.χ₄ (↑(2:ℕ))=0 by decide,Int.cast_zero]

lemma lower (hN : 0<N) : 2/3 ≤ partialChi N := by
  have h1 : partialChi 1=1 := by simp [partialChi,total,coeff,chi_one]
  by_cases h : N=1
  · rw [h,h1]; norm_num
  have h2 : partialChi 2=1 := by
    change total coeff (1+1)=1
    rw [total_step,show total coeff 1=1 from h1]
    simp [coeff,chi_two]
  have hh := (abs_le.mp (tail (show 2≤N by omega))).1
  rw [h2] at hh
  norm_num at hh
  linarith

noncomputable def ld (d : ℕ) : ℝ := log d/d

lemma ld_decreasing (hn : 2<N) : ld (N+1)≤ld N := by
  have hp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hg := log_le_log (by norm_num : (0:ℝ)<3) (show (3:ℝ)≤N by exact_mod_cast hn)
  unfold ld
  push_cast
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith [log_increment N,log_three_gt_d9]

lemma weighted (N : ℕ) : |total (fun i => log i*coeff i) N|≤1 := by
  have he : (fun i : ℕ => log i*coeff i)=(fun i => chi i*ld i) := by
    funext i
    unfold coeff ld; ring
  rw [he]
  change |alt ld N|≤1
  have hz : alt ld 0=0 := total_zero _
  have h1 : alt ld 1=0 := by
    rw [show (1:ℕ)=0+1 by rfl,alt_step,hz]; simp [ld]
  have h2 : alt ld 2=0 := by
    rw [show (2:ℕ)=1+1 by rfl,alt_step,h1,chi_two]; ring
  by_cases h : 2≤N
  · have hu := alt_bound ld h (by
      intro n hn
      exact div_nonneg (log_nonneg (by exact_mod_cast (show 1≤n by omega))) (by positivity))
      (fun _ => ld_decreasing)
    rw [h2,sub_zero] at hu
    refine hu.trans ?_
    norm_num [ld]
    have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    linarith
  interval_cases N <;> simp [h1,hz]


end FourSquareRefinement.Weight
