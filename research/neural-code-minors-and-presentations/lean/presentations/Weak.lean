import Universal
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Fintype.Powerset

namespace Neural

variable {α β : Type} {C : Code β} {G : Code α}

def Weak (f : ↥G → ↥C) : Prop :=
  ∀ (δ : Type) [Finite δ] (K : Code δ), Simplicial K →
  ∀ g : ↥K → ↥C, Morph g → Function.Surjective g →
    ∃ h : ↥K → ↥G, Morph h ∧ g = f ∘ h

-- The absent words of each pattern form a principal ideal locally.
abbrev Pattern (C : Code β) :=
  {p : Set ↥C // ∀ c : C, ∃ d : C, ∀ x : C, x ≤ d ↔ x ≤ c ∧ x ∉ p}

def signature (x : C) : Set (Pattern C) := {p | x ∈ p.val}

theorem signature_le (ic : IntersectionComplete C) (x y : C) : signature x ⊆ signature y ↔ x ≤ y := by
  constructor
  · intro h
    by_contra hn
    let p : Pattern C := ⟨{z | ¬ z ≤ y}, fun c =>
      ⟨⟨c.val ∩ y.val, ic c.property y.property⟩, fun z => by
        change z.val ⊆ c.val ∩ y.val ↔ z ≤ c ∧ ¬ ¬ z ≤ y
        rw [Set.subset_inter_iff, not_not]
        rfl⟩⟩
    exact (show ¬ y ≤ y from h (show p ∈ signature x from hn)) le_rfl
  · intro h p hx
    by_contra hy
    obtain ⟨d, hd⟩ := p.property y
    exact ((hd x).mp (h.trans ((hd y).mpr ⟨le_rfl, hy⟩))).2 hx

def family (C : Code β) : Code (Pattern C) :=
  {S | ∃ c : C, ∀ x : C, signature x ⊆ S → x ≤ c}

theorem family_down : Simplicial (family C) := by
  rintro s t ⟨c, hc⟩ h
  exact ⟨c, fun x hx => hc x (hx.trans h)⟩

section
variable [Finite β] (ic : IntersectionComplete C)


theorem cuts (c : C) (P : Set (Pattern C)) :
    ∃ d : C, ∀ x : C, x ≤ d ↔ x ≤ c ∧ ∀ p ∈ P, x ∉ p.val := by
  induction P, Set.toFinite P using Set.Finite.induction_on with
  | empty => exact ⟨c, by simp⟩
  | @insert p s _ _ ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨e, he⟩ := p.property d
    refine ⟨e, fun x => ?_⟩
    rw [he, hd]
    simp only [Set.forall_mem_insert]
    tauto

theorem principal (S : family C) :
    ∃ d : C, ∀ x : C, x ≤ d ↔ signature x ⊆ S.val := by
  obtain ⟨c, hc⟩ := S.property
  obtain ⟨d, hd⟩ := cuts c (S.valᶜ)
  refine ⟨d, fun x => ?_⟩
  rw [hd]
  constructor
  · intro h p hp
    by_contra hn
    exact h.2 p hn hp
  · exact fun h => ⟨hc x h, fun _ hn hx => hn (h hx)⟩

include ic

theorem minimum (s : Set β) (c : C) (h : s ⊆ c.val) (A : Set ↥C) :
    ∃ d : C, s ⊆ d.val ∧ ∀ x ∈ A, s ⊆ (x : ↥C).val → d ≤ x := by
  induction A, Set.toFinite A using Set.Finite.induction_on with
  | empty => exact ⟨c, h, by simp⟩
  | @insert a t _ _ ih =>
    obtain ⟨d, hd, hm⟩ := ih
    by_cases ha : s ⊆ a.val
    · refine ⟨⟨d.val ∩ a.val, ic d.property a.property⟩, Set.subset_inter hd ha, ?_⟩
      rintro x (rfl | hx) hs
      · exact Set.inter_subset_right
      · exact Set.inter_subset_left.trans (hm x hx hs)
    · refine ⟨d, hd, ?_⟩
      rintro x (rfl | hx) hs
      · exact (ha hs).elim
      · exact hm x hx hs

theorem decoder :
    ∃ f : ↥(family C) → ↥C, Morph f ∧ Function.Surjective f ∧
      ∀ S x, x ≤ f S ↔ signature x ⊆ S.val := by
  choose f hf using (principal (C := C))
  refine ⟨f, ?_, ?_, hf⟩
  · rintro T (he | ⟨s, hs⟩)
    · exact .inl fun x => he (f x)
    by_cases h : ∃ c : C, s ⊆ c.val
    · obtain ⟨c, hc⟩ := h
      obtain ⟨d, hd, hm⟩ := minimum ic s c hc Set.univ
      refine .inr ⟨signature d, fun S => ?_⟩
      rw [Set.mem_preimage, hs, ← hf]
      exact ⟨hm _ (Set.mem_univ _), fun le => hd.trans le⟩
    · exact .inl fun S hx => h ⟨f S, (hs _).mp hx⟩
  · intro c
    let S : family C := ⟨signature c, c, fun x => (signature_le ic x c).mp⟩
    exact ⟨S, le_antisymm ((signature_le ic _ _).mp ((hf S _).mp le_rfl))
      ((hf S c).mpr Set.Subset.rfl)⟩

end

theorem requirements (sg : Simplicial G) (g : ↥G → ↥C) (hg : Morph g)
    (og : Function.Surjective g) (x : C) :
    ∃ a : G, ∀ t : G, x ≤ g t ↔ a ≤ t := by
  obtain ⟨b, e⟩ := og x
  let T : Set ↥C := {z | x ≤ z}
  have hb : b ∈ g ⁻¹' T := show x ≤ g b by rw [e]
  rcases hg T (.inr ⟨x.val, fun _ => Iff.rfl⟩) with he | ⟨s, hs⟩
  · exact (he _ hb).elim
  · exact ⟨⟨s, sg b.property ((hs b).mp hb)⟩, hs⟩

theorem patterns (sg : Simplicial G) (g : ↥G → ↥C) (og : Function.Surjective g)
    (a : ↥C → ↥G) (ha : ∀ x t, x ≤ g t ↔ a x ≤ t) :
    ∃ p : α → Pattern C, ∀ i x, x ∈ (p i).val ↔ i ∈ (a x).val := by
  have good (i : α) (c : C) : ∃ d : C, ∀ x : C, x ≤ d ↔ x ≤ c ∧ i ∉ (a x).val := by
    obtain ⟨t, rfl⟩ := og c
    let u : G := ⟨t.val \ {i}, sg t.property Set.sdiff_subset⟩
    refine ⟨g u, fun x => ?_⟩
    rw [ha, ha]
    constructor
    · intro h
      exact ⟨fun _ hn => (h hn).1, fun hi => (h hi).2 rfl⟩
    · rintro ⟨h, hn⟩ j hj
      exact ⟨h hj, fun e => hn ((show j = i from e) ▸ hj)⟩
  exact ⟨fun i => ⟨{x | i ∈ (a x).val}, good i⟩, fun _ _ => Iff.rfl⟩

theorem weak_presentation [Finite β] (ic : IntersectionComplete C) :
    ∃ (δ : Type) (_ : Finite δ) (K : Code δ), Simplicial K ∧
      ∃ f : ↥K → ↥C, Morph f ∧ Function.Surjective f ∧ Weak f := by
  obtain ⟨f, mf, sf, hf⟩ := decoder ic
  refine ⟨Pattern C, inferInstance, family C, family_down, f, mf, sf, ?_⟩
  intro δ _ K sk g mg og
  choose a ha using requirements sk g mg og
  obtain ⟨p, hp⟩ := patterns sk g og a ha
  let H (t : K) : Set (Pattern C) := {q | ∀ i, p i = q → i ∈ t.val}
  have key (x : C) (t : K) : signature x ⊆ H t ↔ x ≤ g t := by
    rw [ha]
    constructor
    · exact fun h i hi => h (show p i ∈ signature x from (hp i x).mpr hi) i rfl
    · rintro h _ hq i rfl
      exact h ((hp i x).mp hq)
  let h : ↥K → ↥(family C) := fun t => ⟨H t, g t, fun x => (key x t).mp⟩
  refine ⟨h, ?_, funext fun t => ?_⟩
  · rintro T (he | ⟨s, hs⟩)
    · exact .inl fun t => he (h t)
    refine .inr ⟨p ⁻¹' s, fun t => ?_⟩
    rw [Set.mem_preimage, hs]
    constructor
    · exact fun b i hi => b hi i rfl
    · rintro b _ hq i rfl
      exact b hq
  · exact le_antisymm ((hf (h t) _).mpr ((key _ t).mpr le_rfl))
      ((key _ t).mp ((hf (h t) _).mp le_rfl))

#print axioms weak_presentation

end Neural
