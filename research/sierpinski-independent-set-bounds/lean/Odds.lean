import Geometry

open Finset
noncomputable section
namespace Gasket
variable {A : Type} [DecidableEq A] [Fintype A] {w : Weight A}

def alpha (w : Weight A) (i : A) := w {i} / w ∅
def zeta (w : Weight A) (i : A) := w univ / w (univ.erase i)

omit [Fintype A] in
lemma alpha_pos (h : Good w) (i : A) : 0 < alpha w i := div_pos (h.pos _) (h.pos _)
lemma zeta_pos (h : Good w) (i : A) : 0 < zeta w i := div_pos (h.pos _) (h.pos _)
lemma zeta_le (h : Good w) (i : A) : zeta w i ≤ 1 :=
  (div_le_one (h.pos _)).mpr (h.anti (subset_univ _))

lemma add_odds (h : Good w) (i j : A) {s : Finset A} (hj : j ∉ s) :
    alpha w i * w s ≤ w (insert j s) ∧ w (insert j s) ≤ zeta w i * w s := by
  have h₁ := h.lsm s {j}
  have h₂ := h.lsm (insert j s) (univ.erase j)
  rw [inter_singleton_of_notMem hj, union_singleton] at h₁
  have he : insert j s ∩ univ.erase j = s := by ext; simp; grind
  rw [he, union_erase_of_mem (mem_insert_self j s)] at h₂
  simp only [union_eq_right.mpr (subset_univ _)] at h₂
  have h₃ := h.symm (Equiv.swap i j) {i}
  have h₄ := h.symm (Equiv.swap i j) (univ.erase i)
  simp only [map_singleton, map_erase, map_univ_equiv, Equiv.coe_toEmbedding,
    Equiv.swap_apply_left] at h₃ h₄
  unfold alpha zeta
  rw [← h₃, ← h₄, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ (h.pos _), le_div_iff₀ (h.pos _)]
  constructor
  · rwa [mul_comm (w {j}), mul_comm _ (w ∅)]
  · rwa [mul_comm (w univ)]

lemma alpha_le_zeta (h : Good w) (i : A) : alpha w i ≤ zeta w i := by
  have he := add_odds h i i (notMem_empty i)
  exact le_of_mul_le_mul_right (he.1.trans he.2) (h.pos _)

lemma sandwich (h : Good w) (i : A) (s : Finset A) :
    geom (w ∅) (alpha w i) s ≤ w s ∧ w s ≤ geom (w ∅) (zeta w i) s := by
  unfold geom
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    obtain ⟨l,u⟩ := add_odds h i j hj
    rw [card_insert_of_notMem hj, pow_succ', pow_succ', mul_left_comm (w ∅) (alpha w i),
      mul_left_comm (w ∅) (zeta w i)]
    exact ⟨(mul_le_mul_of_nonneg_left ih.1 (alpha_pos h i).le).trans l,
      u.trans (mul_le_mul_of_nonneg_left ih.2 (zeta_pos h i).le)⟩

lemma glue_odds (h : Good w) (i : A) {s : Finset A} (hi : i ∉ s) :
    alpha w i * glue w s ≤ glue w (insert i s) ∧ glue w (insert i s) ≤ zeta w i * glue w s := by
  have hrow (t : Finset (Edge A)) :
      row i (insert i s) t = insert i (row i s t) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  have hs (t : Finset (Edge A)) :
      alpha w i * term w s t ≤ term w (insert i s) t ∧
      term w (insert i s) t ≤ zeta w i * term w s t := by
    have hp : ∏ j ∈ univ.erase i, w (row j (insert i s) t) =
        ∏ j ∈ univ.erase i, w (row j s t) := by
      refine prod_congr rfl fun j hj => congrArg w ?_
      ext k
      simp [(mem_erase.mp hj).1]
    have hn : i ∉ row i s t := by simp [hi]
    have ha := add_odds h i i hn
    have hnn : 0 ≤ ∏ j ∈ univ.erase i, w (row j s t) :=
      prod_nonneg fun _ _ => (h.pos _).le
    unfold term
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => w (row j (insert i s) t))
      (mem_univ i), hp, hrow, ← mul_assoc, ← mul_assoc (zeta w i)]
    exact ⟨mul_le_mul_of_nonneg_right ha.1 hnn, mul_le_mul_of_nonneg_right ha.2 hnn⟩
  unfold glue
  rw [mul_sum, mul_sum]
  exact ⟨sum_le_sum fun t _ => (hs t).1, sum_le_sum fun t _ => (hs t).2⟩

lemma alpha_step (h : Good w) (i : A) : alpha w i ≤ alpha (glue w) i :=
  (le_div_iff₀ ((glue_good h).pos _)).mpr (glue_odds h i (notMem_empty i)).1

lemma zeta_step (h : Good w) (i : A) : zeta (glue w) i ≤ zeta w i := by
  apply (div_le_iff₀ ((glue_good h).pos _)).mpr
  simpa using (glue_odds h i (notMem_erase i univ)).2

end Gasket
