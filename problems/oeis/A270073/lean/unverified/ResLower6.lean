import ResBasic6
namespace FourSquareRefinement.Residue
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M i d : ℕ} {k : Fin 7}

noncomputable def ct (k : Fin 7) (n : ℕ) := ch k n/n
noncomputable def val (k : Fin 7) (N : ℕ) := total (ct k) N

lemma link (k : Fin 7) (N : ℕ) : val k N=W k (fun i => 1/i) N := by
  simp [val,W,ct,total,div_eq_mul_inv]

lemma low4 (k : Fin 7) : 1/2+P k 4/5≤val k 4 := by
  have hh := start k
  unfold val
  rw [total_step _ 3,total_step _ 2,total_step _ 1,total_step _ 0,total_zero]
  unfold ct
  have h0 := P_step k 0
  have h1 := P_step k 1
  have h2 := P_step k 2
  have h3 := P_step k 3
  norm_num at *
  linarith

lemma low (k : Fin 7) (hn : 4≤N) : 1/10≤val k N := by
  suffices h : 1/10+(P k N+2)/(N+1:ℝ)≤val k N by
    exact le_trans (le_add_of_nonneg_right (div_nonneg (by linarith [(size k N).1]) (by positivity))) h
  induction N,hn using Nat.le_induction with
  | base => norm_num;linarith [low4 k]
  | succ n hn ih =>
    rw [val,total_step,← val,ct,Nat.cast_succ]
    have he := div_le_div_of_nonneg_left (show 0≤P k (n+1)+2 by linarith [(size k (n+1)).1])
      (by positivity : 0<(n:ℝ)+1) (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))
    apply le_trans (add_le_add le_rfl he)
    rw [P_step,add_right_comm (P k n),add_div (P k n+2)]
    linarith only [ih]

lemma cutoff (k : Fin 7) (h : M≤N) :
    |val k N-val k M| ≤ 8/((M:ℝ)+1) := by
  rw [link,link]
  have he := W_tail k (fun i => 1/i) h (fun _ _ => by positivity)
    (fun i hi => by apply one_div_le_one_div_of_le (by exact_mod_cast (show 0< i by omega));norm_cast;omega)
  simpa [div_eq_mul_inv] using he

end FourSquareRefinement.Residue
