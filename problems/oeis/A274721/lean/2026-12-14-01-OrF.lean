import OrE
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation

theorem deficit_le {s : Finset (Fin K)} (f : Fin K → ℕ) (hf : Set.InjOn f s) (d : ℕ) :
    2 * (∑ h ∈ s, (d-f h)) ≤ d*(d+1) := by
  let R := s.image f
  have b : ∑ i ∈ R, (d-i) ≤ ∑ i ∈ Finset.range d, (d-i) := by
    calc
      _ ≤ ∑ i ∈ R ∪ Finset.range d, (d-i) :=
        Finset.sum_le_sum_of_subset (Finset.subset_union_left)
      _ = _ := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro i _ hi
        exact Nat.sub_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hi))
  unfold R at b
  rw [Finset.sum_image hf,← Fin.sum_univ_eq_sum_range (fun i => d-i)] at b
  have := Sharp.range_sum d d le_rfl
  omega

theorem index_bound {s : Pick K N} {E : Col K → ℕ} {err : Col K → ℂ} {A : ℂ}
    (hne : (pieces s E err A).det ≠ 0) {d : ℕ} (hd : K = 2*d) :
    ∑ h ∈ good s, (K+h.val) ≤ (∑ h ∈ good s, pickVal s h) + d*d := by
  obtain ⟨hi,hj⟩ := distinct hne
  have b := deficit_le (s:=good s) (fun h => pickVal s h - K) (by
    intro g hg h hh he
    apply hj hg hh
    have := hi g hg
    have := hi h hh
    dsimp at he
    omega) d
  have c := deficit_le (s:=good s) (fun h => K-1-h.val) (by
    intro g _ h _ e
    apply Fin.ext
    dsimp at e
    omega) (d-1)
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => K+h.val)
    (g:=fun h => pickVal s h + (d-(pickVal s h - K)) + (d-1-(K-1-h.val))) (by
      intro h hh
      have := hi h hh
      omega)
  simp only [Finset.sum_add_distrib] at a ⊢
  have t : d*(d+1)+(d-1)*(d-1+1) = 2*(d*d) := by
    cases d with
    | zero => rfl
    | succ d => simp only [Nat.succ_sub_one]; ring
  omega

end
end OMA.A274721.Rotation
