import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

namespace Neural
open Finset
abbrev Family (X : Type) := Finset (Finset X)

variable {X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def ClosedUnderMeet (S : Family X) := ∀ s ∈ S, ∀ t ∈ S, s ∩ t ∈ S
instance (S : Family X) : Decidable (ClosedUnderMeet S) := by
  unfold ClosedUnderMeet
  infer_instance

-- All proper trunks, including the empty one. The neurons are columns in N.
def Generated (N : Family X) (s : Finset X) : Prop :=
  s = ∅ ∨ ∃ A : Family X, A ⊆ N ∧ A.Nonempty ∧ ∀ x, x ∈ s ↔ ∀ a ∈ A, x ∈ a

theorem generated_closed {N : Family X} {s t : Finset X}
    (hs : Generated N s) (ht : Generated N t) : Generated N (s ∩ t) := by
  rcases hs with rfl | ⟨A,hA,ha,ea⟩
  · exact .inl (empty_inter _)
  rcases ht with rfl | ⟨B,hB,hb,eb⟩
  · exact .inl (inter_empty _)
  refine .inr ⟨A ∪ B, union_subset hA hB, ha.mono subset_union_left, ?_⟩
  intro x
  simp only [mem_inter, ea, eb, mem_union]
  exact ⟨fun ⟨p,q⟩ a h => h.elim (p a) (q a),
    fun h => ⟨fun a m => h a (.inl m), fun a m => h a (.inr m)⟩⟩

omit [DecidableEq X] in
theorem single_column {N : Family X} {s : Finset X} (hs : s ∈ N) : Generated N s :=
  .inr ⟨{s}, singleton_subset_iff.mpr hs, singleton_nonempty _, by simp⟩

theorem saturated (N : Family X) (zero : ∅ ∈ N) (cl : ClosedUnderMeet N) (s : Finset X) :
    Generated N s ↔ s ∈ N := by
  refine ⟨?_, single_column⟩
  rintro (rfl | ⟨A,hA,ha,e⟩)
  · exact zero
  induction A using Finset.induction_on generalizing s with
  | empty => simp at ha
  | @insert a A _ ih =>
    obtain ⟨mem,sub⟩ := insert_subset_iff.mp hA
    rcases A.eq_empty_or_nonempty with rfl | hn
    · have : s = a := by ext x; simp [e]
      exact this.symm ▸ mem
    classical
    obtain ⟨b, hb⟩ := hn
    let u := b.filter (fun x => ∀ c ∈ A, x ∈ c)
    have hu : ∀ x, x ∈ u ↔ ∀ c ∈ A, x ∈ c := by
      intro x
      unfold u; rw [mem_filter]
      exact ⟨And.right, fun h => ⟨h b hb, h⟩⟩
    have eq : s = a ∩ u := by ext x; simp [e,hu]
    rw [eq]
    exact cl a mem u (ih u sub ⟨b,hb⟩ hu)

-- A lossless representation with one neuron per proper trunk (including a silent one).
structure Code where
  Row : Type
  finite : Fintype Row
  eqDec : DecidableEq Row
  tr : Family Row
  zero : ∅ ∈ tr
  cl : @ClosedUnderMeet Row eqDec tr
  blank : ∃ x, ∀ s ∈ tr, x ∉ s
  sep : ∀ x y : Row, (∀ s ∈ tr, x ∈ s ↔ y ∈ s) → x = y

attribute [instance] Code.finite Code.eqDec

-- Starting instead with arbitrary columns of a code gives such a structure.
noncomputable def ofColumns [Fintype X] (N : Family X)
    (blank : ∃ x, ∀ s ∈ N, x ∉ s)
    (sep : ∀ x y : X, (∀ s ∈ N, x ∈ s ↔ y ∈ s) → x = y) : Code := by
  classical
  let T := univ.filter (Generated N)
  have mem (s) : s ∈ T ↔ Generated N s := by simp [T]
  refine ⟨X, inferInstance, inferInstance, T, (mem _).mpr (.inl rfl),
    fun s hs t ht => (mem _).mpr (generated_closed ((mem _).mp hs) ((mem _).mp ht)), ?_,
    fun x y h => sep x y fun s hs => h s ((mem _).mpr (single_column hs))⟩
  obtain ⟨x,hx⟩ := blank
  refine ⟨x, fun s hs => ?_⟩
  rcases (mem _).mp hs with rfl | ⟨A,hA,⟨a,ha⟩,e⟩
  · simp
  exact fun m => hx a (hA ha) ((e x).mp m a ha)

def rank (C : Code) := C.tr.card - 1

def Morph (C D : Code) (f : C.Row → D.Row) :=
  ∀ s ∈ D.tr, ∃ t ∈ C.tr, ∀ x, x ∈ t ↔ f x ∈ s

def Minor (D C : Code) := ∃ f : C.Row → D.Row, Function.Surjective f ∧ Morph C D f

def move (e : X ≃ Y) (T : Family X) : Family Y := T.image (Finset.image e)

omit [DecidableEq X] in
theorem move_comp (e : X ≃ Y) (g : Y ≃ Z) (T : Family X) :
    move (e.trans g) T = move g (move e T) := by
  simp [move, image_image, Function.comp_def]

theorem move_id (T : Family X) : move (Equiv.refl X) T = T := by
  simp [move, show (Finset.image (id : X → X)) = id by funext s; simp]

omit [DecidableEq X] in
theorem move_mono (e : X ≃ Y) {S T : Family X} (h : S ⊆ T) : move e S ⊆ move e T :=
  image_mono _ h

theorem move_inv (e : X ≃ Y) (T : Family X) : move e.symm (move e T) = T := by
  rw [← move_comp, Equiv.self_trans_symm, move_id]

theorem move_closed (e : X ≃ Y) {T : Family X} (h : ClosedUnderMeet T) :
    ClosedUnderMeet (move e T) := by
  intro s hs t ht
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
  obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
  rw [← image_inter _ _ e.injective]
  exact mem_image_of_mem _ (h _ hu _ hv)

theorem morph_iff {C D : Code} (e : C.Row ≃ D.Row) :
    Morph C D e ↔ D.tr ⊆ move e C.tr := by
  constructor
  · intro h s hs
    obtain ⟨t,ht,he⟩ := h s hs
    refine mem_image.mpr ⟨t,ht,?_⟩
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp [he]
  · intro h s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (h hs)
    exact ⟨t,ht,by simp⟩

def Iso (C D : Code) := ∃ e : C.Row ≃ D.Row, move e C.tr = D.tr

theorem iso_def (C D : Code) :
    Iso C D ↔ ∃ e : C.Row ≃ D.Row, Morph C D e ∧ Morph D C e.symm := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,(morph_iff e).mpr h.ge,(morph_iff e.symm).mpr ?_⟩
    rw [← h, move_inv]
  · rintro ⟨e,h,k⟩
    have p := move_mono e ((morph_iff e.symm).mp k)
    rw [← move_comp, Equiv.symm_trans_self, move_id] at p
    exact ⟨e, Subset.antisymm p ((morph_iff e).mp h)⟩

-- Reading a saturated table as a neuron code and regenerating its trunks
-- returns the same representative up to isomorphism.
theorem realize (C : Code) : Iso C (ofColumns C.tr C.blank C.sep) := by
  refine ⟨Equiv.refl C.Row, ?_⟩
  change move (Equiv.refl C.Row) C.tr = (ofColumns C.tr C.blank C.sep).tr
  rw [move_id]
  classical
  change C.tr = univ.filter (Generated C.tr)
  ext s
  simp [saturated _ C.zero C.cl]

theorem rank_iso {C D : Code} (h : Iso C D) : rank C = rank D := by
  obtain ⟨e,he⟩ := h
  unfold rank
  rw [← he,move,card_image_of_injective _ (image_injective e.injective)]

def orbit (C : Code) : Set Code := {D | Iso C D}

theorem orbit_eq {C D : Code} : orbit C = orbit D ↔ Iso C D := by
  constructor
  · intro h
    change D ∈ orbit C
    rw [h]
    exact ⟨Equiv.refl _,move_id _⟩
  · rintro ⟨e,h⟩
    ext A
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨e.symm.trans g, by rw [move_comp, ← h, move_inv, hg]⟩
    · rintro ⟨g,hg⟩
      exact ⟨e.trans g, by rw [move_comp, h, hg]⟩

def level (L H : Code) (r : ℕ) : Set (Set Code) :=
  {c | ∃ D, Minor L D ∧ Minor D H ∧ rank D = r ∧ orbit D = c}

noncomputable def width (L H : Code) (r : ℕ) := (level L H r).ncard
end Neural
