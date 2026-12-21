import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

/-!
# The exact maximum cyclic goodness for STS(21)

We use sets of sets for a design. The finite weight tests are over positions,
independently of the block set. There is no group action assumption on a design.
-/

namespace Cyclic21

abbrev P := Fin 21

structure STS (V : Type*) where
  blocks : Set (Set V)
  triple : ∀ b ∈ blocks, ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ b = {x, y, z}
  pair : ∀ x y : V, x ≠ y → ∃! b, b ∈ blocks ∧ x ∈ b ∧ y ∈ b

variable {V : Type*}

/-- Number of clockwise steps from s to i. -/
def steps (s i : P) : ℕ := (i.val + 21 - s.val) % 21

/-- The bijection sends each point to its position. -/
def Good (D : STS V) (e : V ≃ P) (k : ℕ) : Prop :=
  ∀ s : P, ∀ b ∈ D.blocks, ¬ ∀ x ∈ b, steps s (e x) < k

/-- Index zero contributes nothing on diagonal ordered pairs. -/
def weight (d : ℕ) : ℤ :=
  [0, -8, -7, -5, -3, -1, 1, 8, 6, 4, 4].getD d 0

def w (p : P × P) : ℤ :=
  weight (min (steps p.1 p.2) (steps p.2 p.1))

set_option maxHeartbeats 5000000 in
theorem total : (∑ p : P × P, w p) = -42 := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem localBound : ∀ i j k : P, w (i,j) + w (j,k) + w (k,i) < 0 →
    ∃ s : P, steps s i < 7 ∧ steps s j < 7 ∧ steps s k < 7 := by
  decide +kernel

end Cyclic21

#print axioms Cyclic21.total
#print axioms Cyclic21.localBound

/-! ## Double counting with ordered pairs -/

namespace Cyclic21

variable {V : Type*} (D : STS V)

/-- Complete a pair to its block, with constant triples on the diagonal. -/
def Completes (x y z : V) : Prop :=
  (x = y ∧ y = z) ∨
  (x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ {x,y,z} ∈ D.blocks)

theorem rotate {x y z : V} (h : Completes D x y z) : Completes D y z x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨h2, h3, h1, ?_⟩
    rw [Set.pair_comm z x, Set.insert_comm y x]
    exact h4

theorem completion_exists (x y : V) : ∃ z, Completes D x y z := by
  by_cases h : x = y
  · exact ⟨y, Or.inl ⟨h, rfl⟩⟩
  obtain ⟨b, ⟨hb,hx,hy⟩, _⟩ := D.pair x y h
  obtain ⟨u,v,t,huv,hvt,htu,rfl⟩ := D.triple b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  have hz : ∃ z : V, (z = u ∨ z = v ∨ z = t) ∧ y ≠ z ∧ z ≠ x := by
    by_contra hn
    have hn' := not_exists.mp hn
    have := hn' u
    have := hn' v
    have := hn' t
    grind
  obtain ⟨z, hz, hyz, hzx⟩ := hz
  refine ⟨z, Or.inr ⟨h,hyz,hzx,?_⟩⟩
  have he : ({x,y,z} : Set V) = {u,v,t} := by
    apply Set.ext
    intro a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  rwa [he]

theorem completion_unique {x y z t : V} (h : Completes D x y z)
    (h' : Completes D x y t) : z = t := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hxy,hyz,hzx,hb⟩
  · rcases h' with ⟨_,e⟩ | ⟨hn,_⟩
    · exact e
    · exact (hn rfl).elim
  rcases h' with ⟨e,_⟩ | ⟨_,_,_,hc⟩
  · exact (hxy e).elim
  have he : ({x,y,z} : Set V) = {x,y,t} :=
    (D.pair x y hxy).unique ⟨hb, by simp, by simp⟩ ⟨hc, by simp, by simp⟩
  have hz : z ∈ ({x,y,t} : Set V) := he ▸ (by simp : z ∈ ({x,y,z} : Set V))
  simpa [hzx,hyz.symm] using hz

variable (e : V ≃ P)

noncomputable def third (i j : P) : P :=
  e (Classical.choose (completion_exists D (e.symm i) (e.symm j)))

theorem third_spec (i j : P) :
    Completes D (e.symm i) (e.symm j) (e.symm (third D e i j)) := by
  rw [third, Equiv.symm_apply_apply]
  exact Classical.choose_spec (completion_exists D (e.symm i) (e.symm j))

theorem rotate_once (i j : P) : third D e j (third D e i j) = i :=
  e.symm.injective (completion_unique D (third_spec D e _ _) (rotate D (third_spec D e i j)))

theorem rotate_twice (i j : P) : third D e (third D e i j) i = j :=
  e.symm.injective (completion_unique D (third_spec D e _ _)
    (rotate D (rotate D (third_spec D e i j))))

/-- Advance along an oriented block. Reversing this move uses the same third point. -/
noncomputable def turn : (P × P) ≃ (P × P) where
  toFun p := (p.2, third D e p.1 p.2)
  invFun p := (third D e p.1 p.2, p.1)
  left_inv := by rintro ⟨i,j⟩; exact Prod.ext (rotate_once D e i j) rfl
  right_inv := by rintro ⟨i,j⟩; exact Prod.ext rfl (rotate_twice D e i j)

/-- At least one of the blocks lies in seven consecutive positions. -/
theorem no_seven : ¬ Good D e 7 := by
  intro good
  have per_pair (p : P × P) :
      0 ≤ w p + w (turn D e p) + w ((turn D e).symm p) := by
    obtain ⟨i,j⟩ := p
    change 0 ≤ w (i,j) + w (j,third D e i j) + w (third D e i j,i)
    rcases third_spec D e i j with ⟨h,h'⟩ | ⟨_,_,_,hb⟩
    · have hij := e.symm.injective h
      have hjk := e.symm.injective h'
      rw [← hjk, hij]
      have diag : ∀ a : P, w (a,a) = 0 := by decide +kernel
      simp [diag]
    · by_contra! neg
      obtain ⟨s,hi,hj,hk⟩ := localBound i j (third D e i j) neg
      apply good s _ hb
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> rwa [Equiv.apply_symm_apply]
  -- Each of the three sums below is the same sum over all ordered pairs.
  have hsum : 0 ≤ ∑ p : P × P, (w p + w (turn D e p) + w ((turn D e).symm p)) :=
    Finset.sum_nonneg (fun p _ => per_pair p)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp, Equiv.sum_comp,
    total] at hsum
  omega

theorem upper {k : ℕ} (good : Good D e k) : k ≤ 6 := by
  by_contra! h
  apply no_seven D e
  intro s b hb hw
  apply good s b hb
  exact fun x hx => lt_of_lt_of_le (hw x hx) h

#print axioms no_seven
#print axioms upper

end Cyclic21

/-! ## The explicit system and its natural sequencing -/

namespace Cyclic21

/-- Third point relative to the first, indexed by the directed difference.
    The starters are 0,1,10 / 0,2,6 / 0,3,8 / 0,7,14. -/
def offset (d : ℕ) : ℕ :=
  [0,10,6,8,19,18,2,14,3,20,1,12,11,16,7,17,13,15,5,4,9].getD d 0

def fill (i j : P) : P :=
  ⟨(i.val + offset (steps i j)) % 21, Nat.mod_lt _ (by decide +kernel)⟩

def family : Set (Set P) := {b | ∃ i j, i ≠ j ∧ b = {i,j,fill i j}}

set_option maxHeartbeats 3000000 in
theorem table : ∀ i j : P, i ≠ j →
    j ≠ fill i j ∧ fill i j ≠ i ∧ fill j i = fill i j ∧
    fill i (fill i j) = j ∧ fill (fill i j) i = j ∧
    fill j (fill i j) = i ∧ fill (fill i j) j = i := by
  decide +kernel

theorem determined (x y : P) (h : x ≠ y) (b : Set P) (hb : b ∈ family)
    (hx : x ∈ b) (hy : y ∈ b) : b = {x,y,fill x y} := by
  obtain ⟨i,j,hij,rfl⟩ := hb
  obtain ⟨hj, hi, hji, hik, hki, hjk, hkj⟩ := table i j hij
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  apply Set.ext
  intro z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  grind

def design : STS P where
  blocks := family
  triple := by
    rintro b ⟨i,j,h,rfl⟩
    exact ⟨i,j,fill i j,h,(table i j h).1,(table i j h).2.1,rfl⟩
  pair := by
    intro x y h
    refine ⟨{x,y,fill x y}, ⟨⟨x,y,h,rfl⟩, by simp, by simp⟩, ?_⟩
    rintro b ⟨hb,hx,hy⟩
    exact determined x y h b hb hx hy

set_option maxHeartbeats 5000000 in
theorem six : ∀ s i j : P, i ≠ j → steps s i < 6 → steps s j < 6 →
    ¬ steps s (fill i j) < 6 := by
  decide +kernel

theorem lower : Good design (Equiv.refl P) 6 := by
  rintro s b ⟨i,j,hij,rfl⟩ hw
  exact six s i j hij (hw i (by simp)) (hw j (by simp)) (hw (fill i j) (by simp))

#print axioms lower

end Cyclic21

/-! ## The extremal value -/

namespace Cyclic21

/-- For every order-21 point type, every design and every sequencing
    have cyclic goodness at most six. -/
theorem all_systems {V : Type*} (D : STS V) (e : V ≃ P) {k : ℕ}
    (h : Good D e k) : k ≤ 6 := upper D e h

/-- Existence over all labelled systems and sequencings on 21 points.
    The lower implication uses one fixed system with the identity order. -/
theorem exact_length (k : ℕ) :
    (∃ (D : STS P) (e : P ≃ P), Good D e k) ↔ k ≤ 6 := by
  constructor
  · rintro ⟨D, e, h⟩
    exact all_systems D e h
  · intro hk
    refine ⟨design, Equiv.refl P, ?_⟩
    intro s b hb hw
    apply lower s b hb
    exact fun x hx => lt_of_lt_of_le (hw x hx) hk

#print axioms all_systems
#print axioms exact_length

end Cyclic21
