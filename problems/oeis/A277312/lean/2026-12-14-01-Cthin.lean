import Cround
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

structure Thinned (I P : Finset ℕ) (B D : ℕ → Finset ℕ) (a : ℕ → ℝ) (ε : ℝ) : Prop where
  sub : ∀ i ∈ P, D i ⊆ B i
  lower : ∀ i ∈ P, a i * mass (B i) - ε ≤ mass (D i)
  against : ∀ i ∈ P, ∀ j ∈ I, mass (D i ∩ B j) ≤ a i * mass (B i ∩ B j) + ε
  pair : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
    mass (D i ∩ D j) ≤ a i * a j * mass (B i ∩ B j) + 2*ε

lemma thin_family_aux {I : Finset ℕ} {B : ℕ → Finset ℕ} {a : ℕ → ℝ} {ε : ℝ}
    (he : 0 ≤ ε) (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ I, 2*(I.card:ℝ)*sqMass (B i) ≤ ε^2)
    (P : Finset ℕ) (hp : P ⊆ I) : ∃ D, Thinned I P B D a ε := by
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by constructor <;> simp⟩
  | @insert i P hnot ih =>
    obtain ⟨hi,hsub⟩ := insert_subset_iff.mp hp
    obtain ⟨D,hD⟩ := ih hsub
    let C := I.image B ∪ P.image D
    have hc : C.card ≤ 2*I.card := (card_union_le ..).trans
      ((Nat.add_le_add card_image_le (card_image_le.trans (card_le_card hsub))).trans_eq
        (two_mul _).symm)
    have hh : C.card * sqMass (B i) ≤ ε^2 := by
      refine le_trans ?_ (hb i hi)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sum_nonneg fun _ _ => sq_nonneg _)
    obtain ⟨E,hE,h⟩ := thin_one (ha i hi).1 (ha i hi).2 he hh
    let F (j : ℕ) := if j = i then E else D j
    have hFi : F i = E := if_pos rfl
    have hF (j : ℕ) (hj : j ∈ P) : F j = D j :=
      if_neg (show j ≠ i from fun he => hnot (he ▸ hj))
    have hj (j : ℕ) (hj : j ∈ P) :
        mass (E ∩ D j) ≤ a i * a j * mass (B i ∩ B j) + 2*ε := by
      have h1 := (abs_le.mp (h (D j) (mem_union_right _ (mem_image_of_mem D hj)))).2
      have h2 := hD.against j hj i hi
      rw [inter_comm (D j),inter_comm (B j)] at h2
      linarith only [h1,mul_le_mul_of_nonneg_left h2 (ha i hi).1,
        mul_le_mul_of_nonneg_right (ha i hi).2 he]
    refine ⟨F,?_,?_,?_,?_⟩
    · intro j hj'
      rcases mem_insert.mp hj' with rfl|hmem
      · rwa [hFi]
      rw [hF j hmem]; exact hD.sub _ hmem
    · intro j hj'
      rcases mem_insert.mp hj' with heq|hmem
      · subst j
        have ht := (abs_le.mp (h (B i) (mem_union_left _ (mem_image_of_mem B hi)))).1
        rw [inter_eq_left.mpr hE,inter_self] at ht
        rw [hFi]; linarith
      rw [hF j hmem]; exact hD.lower _ hmem
    · intro j hj' k hk
      rcases mem_insert.mp hj' with heq|hmem
      · subst j
        have ht := (abs_le.mp (h (B k) (mem_union_left _ (mem_image_of_mem B hk)))).2
        rw [hFi]; linarith only [ht]
      rw [hF j hmem]; exact hD.against _ hmem k hk
    · intro j hj' k hk hne
      rcases mem_insert.mp hj' with heq|hj' <;> rcases mem_insert.mp hk with heq'|hk
      · exact False.elim (hne (heq.trans heq'.symm))
      · subst j
        rw [hFi,hF k hk]; exact hj k hk
      · subst k
        rw [hFi,hF j hj',inter_comm (D j),inter_comm (B j),mul_comm (a j)]; exact hj j hj'
      · rw [hF j hj',hF k hk]; exact hD.pair j hj' k hk hne

#print axioms thin_family_aux
