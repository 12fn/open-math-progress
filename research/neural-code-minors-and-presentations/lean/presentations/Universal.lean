import Mathlib.Data.Set.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finite.Prod

namespace Neural

abbrev Code (α : Type) := Set (Set α)

variable {α β γ : Type} {D : Code α} {C : Code β} {G : Code γ}

def Simplicial (D : Code α) : Prop :=
  ∀ ⦃x y⦄, x ∈ D → y ⊆ x → y ∈ D

def IntersectionComplete (C : Code β) : Prop :=
  ∀ ⦃x y⦄, x ∈ C → y ∈ C → x ∩ y ∈ C

def Trunk (D : Code α) (T : Set ↥D) : Prop :=
  (∀ x, x ∉ T) ∨ ∃ s : Set α, ∀ x : D, x ∈ T ↔ s ⊆ x.val

def Morph (f : ↥D → ↥C) : Prop :=
  ∀ T, Trunk C T → Trunk D (f ⁻¹' T)

def Universal (f : ↥D → ↥C) : Prop :=
  ∀ (δ : Type) [Finite δ] (K : Code δ), Simplicial K →
  ∀ g : ↥K → ↥C, Morph g → Function.Surjective g →
    ∃! h : ↥K → ↥D, Morph h ∧ g = f ∘ h

def HasPresentation (C : Code β) : Prop :=
  ∃ (δ : Type) (_ : Finite δ) (K : Code δ), Simplicial K ∧
    ∃ f : ↥K → ↥C, Morph f ∧ Function.Surjective f ∧ Universal f

def Iso (f : ↥D → ↥C) : Prop :=
  Morph f ∧ ∃ r : ↥C → ↥D, Morph r ∧ Function.LeftInverse r f ∧ Function.RightInverse r f

theorem Morph.comp {f : ↥D → ↥C} {h : ↥G → ↥D} (hf : Morph f) (hh : Morph h) :
    Morph (f ∘ h) :=
  fun T ht => hh _ (hf T ht)

theorem Morph.mono {f : ↥D → ↥C} (hf : Morph f) (x y : D) (h : x.val ⊆ y.val) :
    (f x).val ⊆ (f y).val := by
  let T : Set ↥C := {c | (f x).val ⊆ c.val}
  have hx : x ∈ f ⁻¹' T := Set.Subset.rfl
  rcases hf T (.inr ⟨(f x).val, fun _ => Iff.rfl⟩) with he | ⟨s, hs⟩
  · exact (he x hx).elim
  · exact (hs y).mpr (((hs x).mp hx).trans h)

-- The cone on D has a new vertex none. With the vertex absent the
-- projection keeps just the coordinates in k.
def cone (D : Code α) : Code (Option α) := {x | some ⁻¹' x ∈ D}

theorem cone_simplicial (sd : Simplicial D) : Simplicial (cone D) :=
  fun _ _ hx hy => sd hx (Set.preimage_mono hy)

def project (sd : Simplicial D) (k : Set α) (x : cone D) : D :=
  ⟨{a | some a ∈ x.val ∧ (none ∈ x.val ∨ a ∈ k)},
    sd (show some ⁻¹' x.val ∈ D from x.property) (fun _ ha => ha.1)⟩

theorem project_morph (sd : Simplicial D) (k : Set α) : Morph (project sd k) := by
  rintro T (he | ⟨s, hs⟩)
  · exact .inl fun x => he (project sd k x)
  refine .inr ⟨some '' s ∪ {z | z = none ∧ ¬ s ⊆ k}, ?_⟩
  intro x
  rw [Set.mem_preimage, hs]
  constructor
  · intro h z hz
    rcases hz with ⟨a, ha, rfl⟩ | ⟨rfl, hn⟩
    · exact (h ha).1
    · by_contra hnone
      exact hn fun _ ha => (h ha).2.resolve_left hnone
  · intro h a ha
    refine ⟨h (.inl ⟨a, ha, rfl⟩), ?_⟩
    by_cases hk : s ⊆ k
    · exact .inr (hk ha)
    · exact .inl (h (.inr ⟨rfl, hk⟩))

def layer (x : D) (b : Prop) : cone D :=
  ⟨some '' x.val ∪ {z | z = none ∧ b}, by
    change some ⁻¹' _ ∈ D
    have e : some ⁻¹' (some '' x.val ∪ {z | z = none ∧ b}) = x.val := by ext a; simp
    rw [e]
    exact x.property⟩

theorem project_onto (sd : Simplicial D) (k : Set α) :
    Function.Surjective (project sd k) := by
  intro x
  refine ⟨layer x True, Subtype.ext ?_⟩
  ext a
  simp [project, layer]

theorem separates [Finite α] (sd : Simplicial D) {f : ↥D → ↥C}
    (hf : Morph f) (sf : Function.Surjective f) (u : Universal f)
    (v : α) (hv : {v} ∈ D) :
    f ⟨{v}, hv⟩ ≠ f ⟨∅, sd hv (Set.empty_subset _)⟩ := by
  intro e
  have h : f ∘ project sd ∅ = f ∘ project sd {v} := by
    funext x
    simp only [Function.comp_apply]
    by_cases hn : none ∈ x.val
    · congr 1
      apply Subtype.ext
      ext a
      simp [project, hn]
    by_cases hm : some v ∈ x.val
    · have h₀ : project sd ∅ x = ⟨∅, sd hv (Set.empty_subset _)⟩ := by
        apply Subtype.ext
        ext a
        simp [project, hn]
      have h₁ : project sd {v} x = ⟨{v}, hv⟩ := by
        apply Subtype.ext
        ext a
        simp [project, hn]
        rintro rfl
        exact hm
      rw [h₀, h₁, e]
    · congr 1
      apply Subtype.ext
      ext a
      simp [project, hn]
      grind
  have hu := u _ _ (cone_simplicial sd) _ (hf.comp (project_morph sd ∅))
    (sf.comp (project_onto sd ∅))
  have same : project sd ∅ = project sd {v} :=
    hu.unique ⟨project_morph sd ∅, rfl⟩ ⟨project_morph sd {v}, h⟩
  have bad := congrArg (fun p : ↥(cone D) → ↥D => v ∈ (p (layer ⟨{v}, hv⟩ False)).val) same
  simp [project, layer] at bad

theorem reflects [Finite α] (sd : Simplicial D) {f : ↥D → ↥C}
    (hf : Morph f) (sf : Function.Surjective f) (u : Universal f)
    (x y : D) (le : (f x).val ⊆ (f y).val) : x.val ⊆ y.val := by
  intro v hv
  have hvd := sd x.property (Set.singleton_subset_iff.mpr hv)
  let p : D := ⟨{v}, hvd⟩
  let q : D := ⟨∅, sd hvd (Set.empty_subset _)⟩
  let T : Set ↥C := {c | (f p).val ⊆ c.val}
  have hp : p ∈ f ⁻¹' T := Set.Subset.rfl
  have hy : y ∈ f ⁻¹' T := (hf.mono p x (Set.singleton_subset_iff.mpr hv)).trans le
  rcases hf T (.inr ⟨(f p).val, fun _ => Iff.rfl⟩) with he | ⟨s, hs⟩
  · exact (he p hp).elim
  rcases Set.subset_singleton_iff_eq.mp (show s ⊆ {v} from (hs p).mp hp) with e | e
  · have hq : (f p).val ⊆ (f q).val := (hs q).mpr (e ▸ Set.empty_subset _)
    exact (separates sd hf sf u v hvd (Subtype.ext
      (hq.antisymm (hf.mono q p (Set.empty_subset _))))).elim
  · exact (hs y).mp hy (show v ∈ s by rw [e]; exact rfl)

theorem classification [Finite α] (sd : Simplicial D) (f : ↥D → ↥C) :
    (Morph f ∧ Function.Surjective f ∧ Universal f) ↔ Iso f := by
  constructor
  · rintro ⟨hf, sf, u⟩
    obtain ⟨r, hr⟩ := sf.hasRightInverse
    have inj : Function.Injective f := by
      intro x y e
      apply Subtype.ext
      exact (reflects sd hf sf u x y (by rw [e])).antisymm
        (reflects sd hf sf u y x (by rw [e]))
    refine ⟨hf, r, ?_, fun x => inj (hr (f x)), hr⟩
    rintro T (he | ⟨s, hs⟩)
    · exact .inl fun c => he (r c)
    by_cases h : s ∈ D
    · let p : D := ⟨s, h⟩
      refine .inr ⟨(f p).val, fun c => ?_⟩
      rw [Set.mem_preimage, hs]
      constructor
      · intro hsc
        have a := hf.mono p (r c) hsc
        rwa [hr c] at a
      · intro hc
        exact reflects sd hf sf u p (r c) (by rwa [hr c])
    · exact .inl fun c hc => h (sd (r c).property ((hs (r c)).mp hc))
  · rintro ⟨hf, r, hm, hl, hr⟩
    refine ⟨hf, hr.surjective, ?_⟩
    intro δ _ K _ g hg _
    refine ⟨r ∘ g, ⟨hm.comp hg, funext fun x => (hr (g x)).symm⟩, ?_⟩
    rintro h ⟨_, rfl⟩
    exact funext fun x => (hl (h x)).symm

-- false denotes neuron 1, true denotes neuron 2.
def chain : Code Bool := {x | true ∈ x → false ∈ x}

theorem chain_complete : IntersectionComplete chain :=
  fun _ _ hx hy ha => ⟨hx ha.1, hy ha.2⟩

theorem chain_total (x y : chain) : x.val ⊆ y.val ∨ y.val ⊆ x.val := by
  have hx : true ∈ x.val → false ∈ x.val := x.property
  have hy : true ∈ y.val → false ∈ y.val := y.property
  simp only [Set.subset_def, Bool.forall_bool]
  grind

theorem chain_no_presentation : ¬ HasPresentation chain := by
  rintro ⟨δ, inst, K, sk, f, hf, sf, u⟩
  obtain ⟨_, r, hr, _, inv⟩ := (classification sk f).mp ⟨hf, sf, u⟩
  have total (x y : K) : x.val ⊆ y.val ∨ y.val ⊆ x.val :=
    (chain_total (f x) (f y)).imp (reflects sk hf sf u x y) (reflects sk hf sf u y x)
  let a : chain := ⟨∅, by simp [chain]⟩
  let b : chain := ⟨{false}, by simp [chain]⟩
  let c : chain := ⟨Set.univ, by simp [chain]⟩
  have vb : ¬ (r b).val ⊆ (r a).val := by
    intro h
    have le := hf.mono _ _ h
    rw [inv b, inv a] at le
    exact le (show false ∈ b.val by exact rfl)
  have wc : ¬ (r c).val ⊆ (r b).val := by
    intro h
    have le := hf.mono _ _ h
    rw [inv c, inv b] at le
    exact Bool.noConfusion (show true = false from le (Set.mem_univ true))
  obtain ⟨v, hv, _⟩ := Set.not_subset.mp vb
  obtain ⟨w, hw, hn⟩ := Set.not_subset.mp wc
  let p : K := ⟨{v}, sk (r b).property (Set.singleton_subset_iff.mpr hv)⟩
  let q : K := ⟨{w}, sk (r c).property (Set.singleton_subset_iff.mpr hw)⟩
  have e : v = w := (total p q).elim (fun h => h (show v ∈ p.val from rfl))
    (fun h => Eq.symm (show w = v from h (show w ∈ q.val from rfl)))
  exact hn (e ▸ hv)

theorem jeffs_negative :
    ¬ ∀ (β : Type) [Finite β] (C : Code β), IntersectionComplete C → HasPresentation C :=
  fun pos => chain_no_presentation (pos Bool chain chain_complete)

#print axioms classification
#print axioms chain_complete
#print axioms chain_no_presentation
#print axioms jeffs_negative

end Neural
