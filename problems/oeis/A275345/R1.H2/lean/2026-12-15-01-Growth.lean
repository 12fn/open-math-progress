import Weights
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def growth (s : Multiset ℕ) (j : ℕ) : ℝ :=
  (s.map (fun e : ℕ => 1+(e : ℝ)/j)).prod

lemma ratio_one (a j : ℕ) (hj : 1 ≤ j) :
    (((a+j).choose a : ℕ) : ℝ) = ((a+j-1).choose a : ℝ) * (1+(a : ℝ)/j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hh := Nat.add_one_mul_choose_eq (a+i) i
  rw [show a+(1+i) = a+i+1 by omega, Nat.add_sub_cancel, Nat.choose_symm_add,
    show a+i+1 = a+(i+1) by omega, Nat.choose_symm_add]
  rw [show a+i+1 = a+(i+1) by omega] at hh
  have he : ((a : ℝ)+(i+1)) * ((a+i).choose i : ℝ) =
      ((a+(i+1)).choose (i+1) : ℝ) * (i+1) := by exact_mod_cast hh
  push_cast
  field_simp
  linarith

lemma growth_step (s : Multiset ℕ) (j : ℕ) (hj : 1 ≤ j) :
    (sigPolyVal s (j+1) : ℝ) = (sigPolyVal s j : ℝ) * growth s j := by
  induction s using Multiset.induction_on with
  | empty => simp [growth, sigPolyVal]
  | cons a s ih =>
    unfold sigPolyVal growth at ih ⊢
    simp only [Multiset.map_cons, Multiset.prod_cons, Nat.cast_mul, ih,
      show a+(j+1)-1 = a+j by omega, ratio_one a j hj]
    ring

lemma growth_min (s : Multiset ℕ) (j : ℕ) :
    1+(s.sum : ℝ)/j ≤ growth s j := by
  induction s using Multiset.induction_on with
  | empty => simp [growth]
  | cons a s ih =>
    rw [Multiset.sum_cons, Nat.cast_add, add_div]
    have he : growth (a ::ₘ s) j = (1+(a : ℝ)/j)*growth s j := by simp [growth]
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    nlinarith [show 0 ≤ ((a : ℝ)/j)*((s.sum : ℝ)/j) by positivity]

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.growth_cross (h : MatchAt s t u) :
    ∃ j : ℕ, 1 ≤ j ∧ growth t j < growth s j := by
  by_contra! hg
  obtain ⟨j,hj,hlt⟩ := h.above
  suffices (sigPolyVal s j : ℝ) ≤ sigPolyVal t j by exact hlt.not_ge (by exact_mod_cast this)
  clear hlt
  induction j, hj using Nat.le_induction with
  | base => simp [sigPolyVal_one]
  | succ j hj ih =>
    rw [growth_step s j hj, growth_step t j hj]
    apply mul_le_mul ih (hg j hj) _ (by positivity)
    exact le_trans (by positivity) (growth_min s j)

lemma MatchAt.multi (h : MatchAt s t u) : 2 ≤ s.card := by
  by_contra! hd
  have hp := Multiset.card_pos.mpr h.sn
  obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
  obtain ⟨j,_,hj⟩ := h.growth_cross
  have he := growth_min t j
  rw [← h.hd, Multiset.sum_singleton] at he
  exact hj.not_ge (by simpa [growth] using he)

lemma MatchAt.large_part (h : MatchAt s t u) :
    (∃ a ∈ s, 3 ≤ a) ∨ (∃ a ∈ t, 3 ≤ a) := by
  by_contra! hn
  have hs : ∀ a ∈ s, a ≤ 2 := fun a ha => by have := hn.1 a ha; omega
  have ht : ∀ a ∈ t, a ≤ 2 := fun a ha => by have := hn.2 a ha; omega
  exact (h.fewer hs ht).not_ge (h.flip.fewer ht hs).le

end
end Granvik
