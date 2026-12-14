import HighStep5
namespace FourSquareRefinement.High
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}

variable [CharP F p]

lemma complete (hc : Fintype.card F=p^2) (hp : 80≤p) (ho : p%2=1)
    {g : F[X]} (hg : g.eval 0≠0) (hd : (X*g).natDegree≤64) :
    (∑ x : F, χ ((X*g).eval x))≤10000*(p:ℝ) := by
  let S := univ.filter (fun x : F => χ ((X*g).eval x)=1)
  have hs : 2*S.card≤p^2+9000*p := upper hc hp hg hd S (e:=1)
    (fun _ hx => chi_power hc (by omega) ho (mem_filter.mp hx).2)
  have hv := sum_estimate (X*g) (mul_ne_zero X_ne_zero (by intro he; simp [he] at hg))
  rw [hc,Nat.cast_pow] at hv
  change _≤2*(S.card:ℝ)+_ at hv
  linarith only [hv,show (2:ℝ)*S.card≤(p:ℝ)^2+9000*p by exact_mod_cast hs,
    show ((X*g).natDegree:ℝ)≤64 by exact_mod_cast hd,show (80:ℝ)≤p by exact_mod_cast hp]

lemma chi_prod {ι : Type*} (A : Finset ι) (g : ι → F) :
    χ (∏ j∈A, g j)= ∏ j∈A, χ (g j) := by
  unfold χ
  rw [map_prod,Int.cast_prod]

lemma singleton_bound (hc : Fintype.card F=p^2) (hp : 80≤p) (ho : p%2=1)
    (a : Fin 64 → F) (j : Fin 64) (hj : ∀ k, a k=a j → k=j) :
    (∑ x : F, ∏ k, χ (x+a k))≤10000*(p:ℝ) := by
  let T := univ.erase j
  let g := ∏ k∈T, (X+C (a k-a j))
  have ht : T.card=63 := by simp [T]
  have hg : g.eval 0≠0 := by
    rw [show g=∏ k∈T, (X+C (a k-a j)) by rfl,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro k hk
    simpa using sub_ne_zero.mpr (fun he => (mem_erase.mp hk).1 (hj k he))
  have hd : (X*g).natDegree≤64 := by
    have he : g.natDegree≤63 := (natDegree_prod_le _ _).trans (by simp only [natDegree_X_add_C,sum_const,ht];norm_num)
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    omega
  have hu := complete hc hp ho hg hd
  rw [← Equiv.sum_comp (Equiv.addRight (a j))] at hu
  convert hu using 1
  apply sum_congr rfl
  intro x _
  rw [← chi_prod,← mul_prod_erase _ _ (mem_univ j)]
  simp only [g,eval_mul,eval_prod,eval_X,eval_add,eval_C,Equiv.coe_addRight]
  congr 2
  apply prod_congr rfl
  intros;ring

end FourSquareRefinement.High
