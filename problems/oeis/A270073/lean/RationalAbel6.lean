import RationalBound6
namespace FourSquareRefinement.RationalSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

open Real

lemma log_tick (h : 0<N) : 1/((N:ℝ)+1)≤log ((N:ℝ)+1)-log N := by
  have hp : 0<(N:ℝ) := by positivity
  have hh := log_le_sub_one_of_pos (show 0<(N:ℝ)/(N+1) by positivity)
  rw [log_div hp.ne' (by positivity)] at hh
  have he : (N:ℝ)/(N+1)=1-1/((N:ℝ)+1) := by field_simp;ring
  linarith

lemma abel_step {s t : ℝ} (h : 0<N) (hs : s≤4*N) :
    s/N+t/(N+1:ℝ) ≤ (s+t)/(N+1:ℝ)+4*(log (N+1:ℝ)-log N) := by
  have hp : 0<(N:ℝ) := by positivity
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (log_tick h) (by norm_num : (0:ℝ)≤4)))
  field_simp
  linarith

lemma abel_aux {f : ArithmeticFunction ℝ} {k : ℝ} (hk : 0≤k)
    (hm : 0<M) (hn : M≤N) (h : ∀ i, M≤ i → i≤N → k*|total f i|≤4*i) :
    k*(H f N-H f M) ≤ k*total f N/N+4+4*(log N-log M) := by
  induction N,hn using Nat.le_induction with
  | base =>
    have hh := h M le_rfl le_rfl
    have he : -4≤k*total f M/M := by
      rw [le_div_iff₀ (by positivity : 0<(M:ℝ))]
      linarith only [hh,mul_le_mul_of_nonneg_left (neg_le_abs (total f M)) hk]
    linarith
  | succ N hn ih =>
    have hh := ih (fun i hi hj => h i hi (by omega))
    have he : k*total f N≤4*N := (mul_le_mul_of_nonneg_left (le_abs_self _) hk).trans
      (h N hn (by omega))
    have ht := abel_step (t:=k*f (N+1)) (by omega) he
    rw [show H f (N+1)=H f N+f (N+1)/(N+1:ℕ) by exact total_step _ _,total_step,Nat.cast_succ,mul_add,add_div] 
    rw [add_div] at ht
    rw [mul_sub,mul_add,← mul_div_assoc]
    linarith

end FourSquareRefinement.RationalSum
