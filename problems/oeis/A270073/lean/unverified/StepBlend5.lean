import StepWeight5
namespace FourSquareRefinement.Stepanov
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

noncomputable def blend (c : Ix r s → F) (T : Ix r s → F[X]) :=
  ∑ a, C (c a)*T a

lemma blend_ne (hQ : 2*h≤Q) (hs : s≤h) {g : F[X]} (hg : g.eval 0≠0)
    {c : Ix r s → F} (hc : c≠0) :
    blend c (term Q h (X*g))≠0 := by
  classical
  let S := univ.filter (fun a => c a≠0)
  have hn : S.Nonempty := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hc
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨a,ha,hl⟩ := S.exists_min_image (wt Q h) hn
  intro he
  have hz := congrArg (fun P : F[X] => P.coeff (wt Q h a)) he
  simp only [blend,finsetSum_coeff,coeff_C_mul,coeff_zero] at hz
  rw [sum_eq_single a] at hz
  · exact (mul_ne_zero (mem_filter.mp ha).2 (order_eq a hg)) hz
  · intro b hb hne
    by_cases he : c b=0
    · rw [he,zero_mul]
    have ht := hl b (mem_filter.mpr ⟨hb,he⟩)
    have hh := lt_of_le_of_ne ht (fun h => hne (wt_inj hQ hs h.symm))
    rw [order_lt _ _ hh,mul_zero]
  simp

lemma blend_le {c : Ix r s → F} {T : Ix r s → F[X]} {N : ℕ}
    (ht : ∀ a, (T a).natDegree≤N) : (blend c T).natDegree≤N := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  apply natDegree_mul_le.trans;rw [natDegree_C,zero_add];exact ht a

lemma term_le (hf : f.natDegree≤4) (a : Ix r s) :
    (term Q h f a).natDegree≤Q*r+s+4*h := by
  unfold term
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have hu := calc
    (X^(Q*a.1.val)*f^(a.2.2.val*h)).natDegree
       ≤ (X^(Q*a.1.val) : F[X]).natDegree+(f^(a.2.2.val*h)).natDegree := natDegree_mul_le
    _ ≤ Q*r+1*h*4 := by rw [natDegree_X_pow,natDegree_pow]; gcongr <;> omega
  omega

end FourSquareRefinement.Stepanov
