import OrF
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation

theorem w1 (hi : i ≤ N) : 1 ≤ W N i := by
  apply le_of_sq_le_sq _ (wp hi).le
  rw [one_pow,ws]
  exact_mod_cast Nat.choose_pos hi

theorem wZ (N i : ℕ) : W N i ≤ Z N := by
  apply le_of_sq_le_sq _ (zp N).le
  rw [ws,Z,Real.sq_sqrt (by positivity)]
  exact_mod_cast Nat.choose_le_two_pow N i

theorem wsym (hi : i ≤ N) : W N (N-i) = W N i := by
  simp [W,Nat.choose_symm hi]

def outside (hn : N = 2*K+23) : Col K ↪ Fin (N+1) where
  toFun := Sum.elim (fun i => ⟨i.val,by omega⟩) (fun i => ⟨N-i.val,by omega⟩)
  inj' := by
    intro a b
    cases a <;> cases b <;> simp [Fin.ext_iff] <;> omega

theorem wprod (hn : N = 2*K+23) {E : Col K → ℕ}
    (hE : ∀ r, E r ≤ N) (hi : Function.Injective E) :
    (∏ i : Col K, W N (idx i)) ≤ (∏ i, W N (E i)) * Z N ^ 24 := by
  let f : Fin (N+1) → ℝ := fun i => W N i.val
  let g : Col K ↪ Fin (N+1) :=
    ⟨fun i => ⟨E i,Nat.lt_succ_of_le (hE i)⟩, fun _ _ he => hi (congrArg Fin.val he)⟩
  let s := Finset.univ.map g
  have a : (∏ i : Col K, W N (idx i)) = ∏ i ∈ Finset.univ.map (outside hn), f i := by
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro i _
    cases i with
    | inl i => rfl
    | inr i => exact (wsym (show i.val ≤ N by omega)).symm
  rw [a]
  have f1 (i : Fin (N+1)) : 1 ≤ f i := w1 (by omega)
  refine (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
    (fun i _ => zero_le_one.trans (f1 i)) (fun i _ _ => f1 i)).trans ?_
  rw [← Finset.prod_mul_prod_compl s f]
  have h : sᶜ.card = 24 := by
    simp only [s,Finset.card_compl,Finset.card_map,Finset.card_univ,Col,
      Fintype.card_sum,Fintype.card_fin]
    omega
  have b : (∏ i ∈ s, f i) = ∏ i, W N (E i) := Finset.prod_map _ _ _
  rw [b,← h,← Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun i _ => zero_le_one.trans (f1 i)) (fun i _ => wZ N _))
    (Finset.prod_nonneg fun i _ => (wp (hE i)).le)

end
end OMA.A274721.Rotation
