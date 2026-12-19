import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-! A cycle obstruction in an edge cut system. -/
namespace Extremal

variable {C E : Type}

/-- An induced subgraph without a sink, required to be nonempty. -/
def Stuck (R : C → C → Prop) (S : Finset C) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, ∃ j ∈ S, R i j

def Peelable (R : C → C → Prop) : Prop := ∀ S, ¬Stuck R S

/-- On a smallest stuck set every choice of a successor is onto. -/
private theorem onto {R : C → C → Prop} {S : Finset C}
    (hs : Stuck R S) (hm : ∀ T, Stuck R T → S.card ≤ T.card)
    (p : S → S) (hp : ∀ i : S, R i (p i)) : Function.Surjective p := by
  classical
  let T := Finset.univ.image (fun i : S => (p i).val)
  have sub : T ⊆ S := by
    intro j h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact (p i).property
  have hT : Stuck R T := by
    constructor
    · obtain ⟨x,hx⟩ := hs.1
      exact ⟨_, Finset.mem_image.mpr ⟨⟨x,hx⟩, Finset.mem_univ _, rfl⟩⟩
    · intro i hi
      let x : S := ⟨i, sub hi⟩
      exact ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, hp x⟩
  have eq := Finset.eq_of_subset_of_card_le sub (hm T hT)
  intro y
  have hy : y.val ∈ T := eq.symm ▸ y.property
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hy
  exact ⟨x, Subtype.ext hx⟩

/-- Extract a nonempty induced permutation with no chords. The minimality
condition also ensures a single cycle, since any orbit is stuck. -/
theorem extract [Fintype C] {R : C → C → Prop} (h : ¬Peelable R) :
    ∃ S : Finset C, Stuck R S ∧ (∀ T, Stuck R T → S.card ≤ T.card) ∧
      ∃ p : Equiv.Perm S, ∀ i j : S, R i j ↔ p i = j := by
  classical
  unfold Peelable at h
  push Not at h
  let U := Finset.univ.filter (Stuck R)
  have hu : U.Nonempty := by
    obtain ⟨t,ht⟩ := h
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image U Finset.card hu
  have hs := (Finset.mem_filter.mp hS).2
  have hm : ∀ T, Stuck R T → S.card ≤ T.card :=
    fun T ht => hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
  have hex : ∀ i : S, ∃ j : S, R i j := by
    intro i
    obtain ⟨j,hj,hr⟩ := hs.2 i i.property
    exact ⟨⟨j,hj⟩,hr⟩
  choose p hp using hex
  have sur := onto hs hm p hp
  have inj := Finite.injective_iff_surjective.mpr sur
  refine ⟨S, hs, hm, Equiv.ofBijective p ⟨inj,sur⟩, ?_⟩
  intro i j
  change R i j ↔ p i = j
  refine ⟨fun hr => ?_, fun he => he ▸ hp i⟩
  let q : S → S := fun x => if x = i then j else p x
  have hq : ∀ x : S, R x (q x) := by
    intro x
    by_cases eq : x = i
    · subst x
      simpa [q] using hr
    · simpa [q,eq] using hp x
  obtain ⟨x,hx⟩ := onto hs hm q hq (p i)
  by_cases eq : x = i
  · subst x
    simpa [q] using hx.symm
  · exact (eq (inj (by simpa [q,eq] using hx))).elim

/-- For an edge x, side x a indicates which component contains edge a
after deletion of x. The diagonal entries are ignored. -/
structure Cuts (E : Type) where
  side : E → E → Bool
  compatible : ∀ {x y a}, x ≠ y → a ≠ x → a ≠ y →
    side x a ≠ side x y → side y a = side y x

namespace Cuts
variable (T : Cuts E)

def Sep (x a b : E) : Prop :=
  x ≠ a ∧ x ≠ b ∧ T.side x a ≠ T.side x b

theorem swap {x a b} (h : T.Sep x a b) : T.Sep x b a :=
  ⟨h.2.1,h.1,Ne.symm h.2.2⟩

/-- A separator of two interior edges separates the original pair. -/
theorem inside {a b x y z} (hx : T.Sep x a b) (hy : T.Sep y a b)
    (hz : T.Sep z x y) : T.Sep z a b := by
  have aux : ∀ u, T.Sep u a b → z ≠ u →
      (z = a ∨ T.side z a = T.side z u) ∧
      (z = b ∨ T.side z b = T.side z u) ∨ T.Sep z a b := by
    intro u hu hzu
    by_cases h : z = a
    · subst z
      left
      refine ⟨Or.inl rfl, Or.inr ?_⟩
      exact T.compatible hu.1 hu.2.1.symm
        (fun he => hu.2.2 (by rw [he])) (Ne.symm hu.2.2)
    by_cases h' : z = b
    · subst z
      left
      refine ⟨Or.inr ?_, Or.inl rfl⟩
      exact T.compatible hu.2.1 hu.1.symm
        (fun he => hu.2.2 (by rw [he])) hu.2.2
    by_cases eq : T.side z a = T.side z b
    · left
      have haux : T.side z a = T.side z u := by
        by_contra hn
        have ha := T.compatible hzu (Ne.symm h) hu.1.symm hn
        have hb := T.compatible hzu (Ne.symm h') hu.2.1.symm (eq ▸ hn)
        exact hu.2.2 (ha.trans hb.symm)
      exact ⟨Or.inr haux, Or.inr (eq.symm.trans haux)⟩
    · exact Or.inr ⟨h,h',eq⟩
  rcases aux x hx hz.1 with ⟨xa,xb⟩ | h
  · rcases aux y hy hz.2.1 with ⟨ya,yb⟩ | h
    · exfalso
      have ab : a ≠ b := fun eq => hx.2.2 (by rw [eq])
      by_cases ha : z = a
      · have hb : z ≠ b := ha.symm ▸ ab
        exact hz.2.2 ((xb.resolve_left hb).symm.trans (yb.resolve_left hb))
      · exact hz.2.2 ((xa.resolve_left ha).symm.trans (ya.resolve_left ha))
    · exact h
  · exact h

variable (col : E → C)

/-- Some edge of colour j is strictly between two edges of colour i. -/
def Arrow (i j : C) : Prop :=
  i ≠ j ∧ ∃ x a b, col x = j ∧ col a = i ∧ col b = i ∧ T.Sep x a b

/-- Condition (3) in the proof expressed on the selected edges. The size condition
says that there is no smaller stuck set, hence the permutation is one cycle. -/
def Pattern : Prop :=
  ∃ S : Finset C, S.Nonempty ∧ (∀ U, Stuck (T.Arrow col) U → S.card ≤ U.card) ∧
  ∃ (p : Equiv.Perm S) (e f : S → E),
    (∀ i : S, p i ≠ i ∧ col (e i) = i ∧ col (f i) = i ∧ e i ≠ f i) ∧
    (∀ i j : S, (T.Sep (e j) (e i) (f i) ↔ p i = j) ∧ ¬T.Sep (f j) (e i) (f i))

theorem pattern_of_stuck [Fintype C] (h : ¬Peelable (T.Arrow col)) : T.Pattern col := by
  classical
  obtain ⟨S,hs,hm,p,hp⟩ := extract h
  have nfp (i : S) : p i ≠ i := fun eq => ((hp i i).mpr eq).1 rfl
  have witness (j : S) : ∃ x, col x = j.val ∧
      ∃ a b, col a = (p.symm j).val ∧ col b = (p.symm j).val ∧ T.Sep x a b := by
    obtain ⟨x,a,b,hx,ha,hb,hs⟩ := ((hp (p.symm j) j).mpr (p.apply_symm_apply j)).2
    exact ⟨x,hx,a,b,ha,hb,hs⟩
  choose e he hw using witness
  have other (i : S) : ∃ y, col y = i.val ∧ T.Sep (e (p i)) (e i) y := by
    obtain ⟨a,b,ha,hb,hs⟩ := hw (p i)
    rw [p.symm_apply_apply] at ha hb
    have diff : e (p i) ≠ e i :=
      fun eq => nfp i (Subtype.ext ((he (p i)).symm.trans ((congrArg col eq).trans (he i))))
    by_cases eq : T.side (e (p i)) (e i) = T.side (e (p i)) a
    · exact ⟨b,hb,diff,hs.2.1,fun hh => hs.2.2 (eq.symm.trans hh)⟩
    · exact ⟨a,ha,diff,hs.1,eq⟩
  choose f hf hsep using other
  have inner (i j : S) : T.Sep (e j) (e i) (f i) ↔ p i = j := by
    constructor
    · intro h
      have diff : i.val ≠ j.val := fun heq => h.1 (congrArg e (Subtype.ext heq.symm))
      exact (hp i j).mp ⟨diff, e j, e i, f i, he j, he i, hf i, h⟩
    · rintro rfl
      exact hsep i
  refine ⟨S,hs.1,hm,p,e,f,?_,fun i j => ⟨inner i j, ?_⟩⟩
  · intro i
    exact ⟨nfp i,he i,hf i,fun eq => (hsep i).2.2 (congrArg _ eq)⟩
  · intro h
    have diff : i.val ≠ j.val := fun heq => h.2.1 (congrArg f (Subtype.ext heq.symm))
    have hij := (hp i j).mp ⟨diff, f j, e i, f i, hf j, he i, hf i, h⟩
    have inside := T.inside ((inner i j).mpr hij) h (hsep j)
    exact nfp j (((inner i (p j)).mp inside).symm.trans hij)

theorem pattern_iff [Fintype C] : T.Pattern col ↔ ¬Peelable (T.Arrow col) := by
  refine ⟨?_,T.pattern_of_stuck col⟩
  rintro ⟨S,hs,_,p,e,f,h,sep⟩ ha
  apply ha S
  refine ⟨hs,?_⟩
  intro i hi
  let x : S := ⟨i,hi⟩
  have diff : i ≠ (p x).val := fun eq => (h x).1 (Subtype.ext eq.symm)
  exact ⟨_, (p x).property, diff, e (p x), e x, f x,
    (h (p x)).2.1, (h x).2.1, (h x).2.2.1, (sep x (p x)).1.mpr rfl⟩

#print axioms pattern_iff

end Cuts
end Extremal
