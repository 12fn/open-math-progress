import LongUpper6
namespace FourSquareRefinement.LongSum
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p m W : ℕ}

variable [CharP F p]


lemma complete (hc : Fintype.card F=p) (hp : 2000000000000≤ m) (hm : m^2≤p) (hl : p≤(m+1)^2) (ho : p%2=1)
    {g : F[X]} (hg : g.eval 0≠0) (hd : (X*g).natDegree≤1000000000) :
    (∑ x : F, χ ((X*g).eval x))≤10^25*(m:ℝ) := by
  let S := univ.filter (fun x : F => χ ((X*g).eval x)=1)
  have hs : 2*S.card≤p+10^24*m := upper hc hp hm hl hg hd S
    (fun _ hx => RationalSum.power hc (by nlinarith) ho (mem_filter.mp hx).2)
  have hv := sum_estimate (X*g) (mul_ne_zero X_ne_zero (by intro he; simp [he] at hg))
  rw [hc] at hv
  change _≤2*(S.card:ℝ)+_ at hv
  linarith only [hv,show (2:ℝ)*S.card≤(p:ℝ)+10^24*m by exact_mod_cast hs,
    show ((X*g).natDegree:ℝ)≤1000000000 by exact_mod_cast hd,show (2000000000000:ℝ)≤ m by exact_mod_cast hp]

lemma singleton_bound {n : ℕ} (hn : n≤1000000000) (hc : Fintype.card F=p) (hp : 2000000000000≤ m) (hm : m^2≤p) (hl : p≤(m+1)^2) (ho : p%2=1)
    (a : Fin n → F) (j : Fin n) (hj : ∀ k, a k=a j → k=j) :
    (∑ x : F, ∏ k, χ (x+a k))≤10^25*(m:ℝ) := by
  let T := univ.erase j
  let g := ∏ k∈T, (X+C (a k-a j))
  have ht : T.card=n-1 := by simp [T]
  have hg : g.eval 0≠0 := by
    rw [show g=∏ k∈T, (X+C (a k-a j)) by rfl,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro k hk
    simpa using sub_ne_zero.mpr (fun he => (mem_erase.mp hk).1 (hj k he))
  have hd : (X*g).natDegree≤1000000000 := by
    have he : g.natDegree≤n-1 := (natDegree_prod_le _ _).trans (by simp only [natDegree_X_add_C,sum_const,ht];norm_num)
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    have := j.isLt;omega
  have hu := complete hc hp hm hl ho hg hd
  rw [← Equiv.sum_comp (Equiv.addRight (a j))] at hu
  convert hu using 1
  apply sum_congr rfl
  intro x _
  rw [← High.chi_prod,← mul_prod_erase _ _ (mem_univ j)]
  simp only [g,eval_mul,eval_prod,eval_X,eval_add,eval_C,Equiv.coe_addRight]
  congr 2
  apply prod_congr rfl
  intros;ring


end FourSquareRefinement.LongSum
