import StepIter5
namespace FourSquareRefinement.Stepanov
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

noncomputable def row (f : F[X]) (h : ℕ) (e : F) (l : ℕ) (a : Ix r s) :=
  X^a.1.val*C (e^a.2.2.val)*(turn f (a.2.2.val*h))^[l] (X^a.2.1.val)

lemma row_le (hf : f.natDegree≤4) {l : ℕ} (hl : l<D) (a : Ix r s) :
    (row f h e l a).natDegree < s+r+4*D := by
  apply lt_of_le_of_lt natDegree_mul_le
  have he := natDegree_mul_le (p:=(X:F[X])^a.1.val) (q:=C (e^a.2.2.val))
  rw [natDegree_X_pow,natDegree_C] at he
  have := turn_many hf (a.2.2.val*h) l a.2.1.val
  omega

lemma row_eval (hQ : (Q:F)=0) (hx : x^Q=x) (he : f.eval x^h=e) (l : ℕ)
    (c : Ix r s → F) :
    (iter f l (blend c (term Q h f))).eval x=(blend c (row f h e l)).eval x := by
  rw [iter_blend,blend,blend,eval_finsetSum,eval_finsetSum]
  apply sum_congr rfl
  intro a _
  simp only [iter_term hQ,row,eval_mul,eval_X,eval_C,eval_pow,pow_mul,hx]
  rw [← he,← pow_mul,mul_comm _ h,pow_mul]

lemma choose_coeff [Fintype F] {N : ℕ} (hd : D*N<r*s*2)
    (T : ℕ → Ix r s → F[X]) (ht : ∀ l<D, ∀ a, (T l a).natDegree<N) :
    ∃ c : Ix r s → F, c≠0 ∧ ∀ l<D, blend c (T l)=0 := by
  classical
  let v := fun (c : Ix r s → F) (a : Fin D × Fin N) =>
    (blend c (T a.1)).coeff a.2
  have hc : Fintype.card (Fin D × Fin N → F)<Fintype.card (Ix r s → F) := by
    simp only [Fintype.card_fun,Ix,Fintype.card_prod,Fintype.card_fin]
    rw [← mul_assoc]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hd
  obtain ⟨a,b,hne,hab⟩ := Fintype.exists_ne_map_eq_of_card_lt v hc
  refine ⟨a-b,sub_ne_zero.mpr hne,?_⟩
  intro l hl
  ext n
  rw [coeff_zero]
  by_cases hn : n<N
  · have he := congrFun hab (⟨l,hl⟩,⟨n,hn⟩)
    change (blend a (T l)).coeff n=(blend b (T l)).coeff n at he
    simp only [blend,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib,coeff_sub] at he ⊢
    exact sub_eq_zero.mpr he
  have hN : 0<N := by
    have hr : 0<r := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) hd))
    have hs : 0<s := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) hd))
    exact lt_of_le_of_lt (Nat.zero_le _) (ht l hl (⟨0,hr⟩,⟨0,hs⟩,0))
  apply coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (blend_le (N:=N-1) (fun i => by have := ht l hl i;omega)) (by omega)

end FourSquareRefinement.Stepanov
