import Base

open Finset
noncomputable section
namespace Gasket

/-- One junction per unordered pair of distinct copies. -/
abbrev Edge (A : Type) [DecidableEq A] [Fintype A] :=
  ↥(powersetCard 2 (univ : Finset A))

variable {A : Type} [DecidableEq A] [Fintype A]

lemma size_two (e : Edge A) : e.val.card = 2 := (mem_powersetCard.mp e.property).2

lemma card_edge : Fintype.card (Edge A) = (Fintype.card A).choose 2 := by
  rw [Fintype.card_coe, card_powersetCard, card_univ]

/-- In copy i, label i is external, label j ≠ i is shared with copy j. -/
def row (i : A) (s : Finset A) (t : Finset (Edge A)) : Finset A :=
  univ.filter fun j => if j = i then i ∈ s else ∃ e ∈ t, e.val = {i,j}

@[simp] lemma mem_row {i j : A} {s : Finset A} {t : Finset (Edge A)} :
    j ∈ row i s t ↔ (if j = i then i ∈ s else ∃ e ∈ t, e.val = {i,j}) := by
  simp [row]

lemma row_inter (i : A) (s s' : Finset A) (t t' : Finset (Edge A)) :
    row i (s ∩ s') (t ∩ t') = row i s t ∩ row i s' t' := by
  ext j
  by_cases h : j = i
  · simp [h]
  simp only [mem_inter, mem_row, if_neg h]
  constructor
  · rintro ⟨e, ⟨he,he'⟩, r⟩
    exact ⟨⟨e, he, r⟩, e, he', r⟩
  · rintro ⟨⟨e, he, r⟩, f, hf, r'⟩
    have : f = e := Subtype.ext (r'.trans r.symm)
    subst f
    exact ⟨e, ⟨he, hf⟩, r⟩

lemma row_union (i : A) (s s' : Finset A) (t t' : Finset (Edge A)) :
    row i (s ∪ s') (t ∪ t') = row i s t ∪ row i s' t' := by
  ext j
  by_cases h : j = i
  · simp [h]
  simp only [mem_union, mem_row, if_neg h]
  aesop

def relabel (p : Equiv.Perm A) : Equiv.Perm (Edge A) :=
  p.finsetCongr.subtypeEquiv (by simp)

lemma row_perm (p : Equiv.Perm A) (i : A) (s : Finset A) (t : Finset (Edge A)) :
    row (p i) (s.map p.toEmbedding) ((relabel p).finsetCongr t) =
      (row i s t).map p.toEmbedding := by
  ext j
  obtain ⟨j,rfl⟩ := p.surjective j
  by_cases h : j = i
  · simp [h]
  simp only [mem_row, p.injective.eq_iff, if_neg h, mem_map_equiv, Equiv.symm_apply_apply,
    Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨e, he, hval⟩
    refine ⟨_, he, ?_⟩
    change p.symm.finsetCongr e.val = _
    simp [hval]
  · rintro ⟨e, he, hval⟩
    refine ⟨relabel p e, by simpa, ?_⟩
    change p.finsetCongr e.val = _
    simp [hval]

def term (w : Weight A) (s : Finset A) (t : Finset (Edge A)) : ℝ :=
  ∏ i, w (row i s t)

def glue (w : Weight A) (s : Finset A) : ℝ := ∑ t, term w s t

lemma glue_mono {w v : Weight A} (hw : 0 ≤ w) (h : w ≤ v) : glue w ≤ glue v :=
  fun _ => sum_le_sum fun _ _ => prod_le_prod (fun _ _ => hw _) (fun _ _ => h _)

lemma glue_good {w : Weight A} (hw : Good w) : Good (glue w) := by
  have ht (s : Finset A) (t : Finset (Edge A)) : 0 < term w s t :=
    prod_pos fun _ _ => hw.pos _
  have ht' (s : Finset A) : 0 ≤ term w s := fun t => (ht s t).le
  constructor
  · exact fun s => sum_pos (fun t _ => ht s t) univ_nonempty
  · intro s s' h
    refine sum_le_sum fun t _ => prod_le_prod (fun _ _ => (hw.pos _).le) fun i _ => hw.anti ?_
    intro j hj
    simp only [mem_row] at hj ⊢
    split <;> split at hj <;> first | exact h hj | assumption | contradiction
  · intro p s
    symm
    refine Fintype.sum_equiv (relabel p).finsetCongr _ _ fun t => ?_
    refine Fintype.prod_equiv p _ _ fun i => ?_
    rw [row_perm, hw.symm]
  · intro s s'
    refine four_functions_theorem_univ _ _ _ _ (ht' s) (ht' s') (ht' _) (ht' _) ?_
    intro t t'
    change term w s t * term w s' t' ≤ term w (s ∩ s') (t ∩ t') * term w (s ∪ s') (t ∪ t')
    unfold term
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => mul_nonneg (hw.pos _).le (hw.pos _).le) ?_
    intro i _
    rw [row_inter, row_union]
    exact hw.lsm _ _

end Gasket
