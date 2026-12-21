import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Bitwise

/-! Graph-level counterexample to the minimum in Conjecture 3.1.
Edges are two-element sets of vertices represented by their binary masks. -/

namespace Five
open Finset
def Hits (x y : ℕ) : Prop := ∃ i, x.testBit i = true ∧ y.testBit i = true

def Matching (m : Finset ℕ) : Prop :=
  (m : Set ℕ).Pairwise (fun x y => ¬ Hits x y)

def MaximalIn (g m : Finset ℕ) : Prop :=
  Matching m ∧ ∀ e ∈ g, e ∉ m → ¬ Matching (insert e m)

open scoped Classical in
noncomputable def zeta (g : Finset ℕ) : ℕ :=
  (g.powerset.filter (MaximalIn g)).card

theorem hits_symm {x y : ℕ} : Hits x y → Hits y x :=
  fun ⟨i,h,k⟩ => ⟨i,k,h⟩

theorem matching_insert {m : Finset ℕ} {a : ℕ} (ha : a ∉ m) :
    Matching (insert a m) ↔ Matching m ∧ ∀ b ∈ m, ¬ Hits a b := by
  let : Std.Symm (fun x y => ¬ Hits x y) := ⟨fun _ _ h k => h (hits_symm k)⟩
  unfold Matching
  rw [coe_insert, Set.pairwise_insert_of_symm]
  exact and_congr_right fun _ =>
    ⟨fun h b hb => h b hb (by rintro rfl; exact ha hb), fun h b hb _ => h b hb⟩

def meet (x y : Nat) : Bool := (x &&& y != 0)

theorem meet_hits {x y : ℕ} : meet x y = true ↔ Hits x y := by
  simp only [meet, bne_iff_ne]
  constructor
  · intro hn
    by_contra h
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    simp only [Nat.zero_testBit]
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> try rfl
    exact (h ⟨i,hx,hy⟩).elim
  · rintro ⟨i,hx,hy⟩ he
    have h := congrArg (fun n : Nat => n.testBit i) he
    simp [Nat.testBit_and,hx,hy] at h

theorem hits_or {x y z : ℕ} : Hits (x ||| y) z ↔ Hits x z ∨ Hits y z := by
  simp [Hits, Nat.testBit_or, or_and_right, exists_or]

theorem hits_zero {x : ℕ} : ¬ Hits 0 x := by simp [Hits]

/- Completions using edges in s. Vertices in u are already used.
    Every edge in r must be hit by u or by the completion. -/
open scoped Classical in
noncomputable def sol (s r : Finset ℕ) (u : ℕ) : Finset (Finset ℕ) :=
  s.powerset.filter fun m =>
    Matching m ∧ (∀ b ∈ m, ¬ Hits u b) ∧
      ∀ e ∈ r, Hits u e ∨ ∃ b ∈ m, Hits b e

theorem mem_sol {s r m : Finset ℕ} {u : ℕ} :
    m ∈ sol s r u ↔ m ⊆ s ∧ Matching m ∧ (∀ b ∈ m, ¬ Hits u b) ∧
        ∀ e ∈ r, Hits u e ∨ ∃ b ∈ m, Hits b e := by
  classical
  rw [sol, mem_filter, mem_powerset]

theorem zeta_eq {g : Finset ℕ} (ne : ∀ a ∈ g, Hits a a) :
    zeta g = (sol g g 0).card := by
  classical
  unfold zeta
  congr 1
  ext m
  rw [mem_sol, mem_filter, mem_powerset]
  simp only [MaximalIn, hits_zero, not_false_eq_true, implies_true, true_and, false_or]
  refine and_congr_right fun _ => and_congr_right fun hm => ?_
  constructor
  · intro h e he
    by_cases hh : e ∈ m
    · exact ⟨e,hh,ne e he⟩
    by_contra hf
    apply h e he hh
    exact (matching_insert hh).2 ⟨hm, fun b hb k => hf ⟨b,hb,hits_symm k⟩⟩
  · intro h e he hn hbad
    obtain ⟨b,hb,k⟩ := h e he
    exact (matching_insert hn).1 hbad |>.2 b hb (hits_symm k)

theorem mem_skip {s r m : Finset ℕ} {u a : ℕ} (ha : a ∉ m) :
    m ∈ sol (insert a s) r u ↔ m ∈ sol s r u := by
  rw [mem_sol, mem_sol, subset_insert_iff, erase_eq_of_notMem ha]

theorem mem_take {s r m : Finset ℕ} {u a : ℕ} (ha : a ∉ m) :
    insert a m ∈ sol (insert a s) r u ↔ ¬ Hits u a ∧ m ∈ sol s r (u ||| a) := by
  rw [mem_sol, mem_sol, subset_insert_iff, erase_insert ha, matching_insert ha]
  simp only [forall_mem_insert, exists_mem_insert, hits_or, not_or, forall_and,
    or_assoc]
  tauto

theorem split_count {s r : Finset ℕ} {u a : ℕ} (ha : a ∉ s) :
    (sol (insert a s) r u).card =
      (sol s r u).card + if meet u a then 0 else (sol s r (u ||| a)).card := by
  split
  · next h =>
    rw [add_zero]
    congr 1
    ext m
    by_cases hm : a ∈ m
    · have h1 : m ∉ sol (insert a s) r u :=
        fun H => (mem_sol.mp H).2.2.1 a hm (meet_hits.mp h)
      have h2 : m ∉ sol s r u := fun H => ha ((mem_sol.mp H).1 hm)
      simp only [h1,h2]
    exact mem_skip hm
  · next h =>
    have hn := mt meet_hits.mpr h
    let T := sol s r (u ||| a)
    have miss : ∀ m ∈ T, a ∉ m := fun m hm k => ha ((mem_sol.mp hm).1 k)
    have hu : sol (insert a s) r u = sol s r u ∪ T.image (insert a) := by
      ext m
      rw [mem_union, mem_image]
      by_cases hm : a ∈ m
      · constructor
        · intro H
          right
          refine ⟨m.erase a, ?_, insert_erase hm⟩
          apply ((mem_take (notMem_erase a m)).mp ?_).2
          rw [insert_erase hm]
          exact H
        · rintro (H | ⟨b,hb,rfl⟩)
          · exact (ha ((mem_sol.mp H).1 hm)).elim
          · exact (mem_take (miss b hb)).mpr ⟨hn,hb⟩
      · rw [mem_skip hm]
        exact ⟨Or.inl, fun H => H.elim id fun ⟨_,_,he⟩ =>
          (hm (he ▸ mem_insert_self _ _)).elim⟩
    have hd : Disjoint (sol s r u) (T.image (insert a)) := by
      rw [disjoint_left]
      intro m hm H
      obtain ⟨b,_,rfl⟩ := mem_image.mp H
      exact ha ((mem_sol.mp hm).1 (mem_insert_self _ _))
    have hi : Set.InjOn (insert a) (↑T : Set (Finset ℕ)) := by
      intro m hm b hb he
      have := congrArg (fun S : Finset ℕ => S.erase a) he
      simpa only [erase_insert (miss m hm), erase_insert (miss b hb)] using this
    rw [hu,card_union_of_disjoint hd,card_image_of_injOn hi]

/-- A take instruction branches over including or skipping its edge.
    A test instruction asks whether an edge is already dominated. -/
inductive Op where
| take (e : Nat)
| test (e : Nat)
open Op

def choices : List Op → List Nat
| [] => []
| take e :: l => e :: choices l
| test _ :: l => choices l

def tests : List Op → List Nat
| [] => []
| take _ :: l => tests l
| test e :: l => e :: tests l

def valid : List Op → Bool
| [] => true
| take _ :: l => valid l
| test e :: l => !(choices l).any (meet e) && valid l

def schedule (todo : List Nat) : List Nat → List Op
| [] => todo.map test
| e :: es =>
  let f := fun x => es.any (meet x)
  take e :: (((e :: todo).filter fun x => !(f x)).map test ++
    schedule ((e :: todo).filter f) es)

def count (used : Nat) : List Op → Nat
| [] => 1
| take a :: l => count used l + if meet used a then 0 else count (used ||| a) l
| test e :: l => if meet used e then count used l else 0

theorem count_eq (l : List Op) (ok : valid l = true) (nd : (choices l).Nodup)
    (u : ℕ) :
    count u l = (sol (choices l).toFinset (tests l).toFinset u).card := by
  induction l generalizing u with
  | nil =>
    have h : sol ∅ ∅ u = {∅} := by
      ext m
      rw [mem_sol, mem_singleton]
      simp only [subset_empty]
      exact ⟨And.left, by rintro rfl; simp [Matching]⟩
    simp [count, choices, tests, h]
  | cons op l ih =>
    cases op with
    | take a =>
      rw [choices, List.nodup_cons] at nd
      have ha : a ∉ (choices l).toFinset := by simpa using nd.1
      rw [count, choices, tests, List.toFinset_cons, split_count ha,
          ih ok nd.2, ih ok nd.2]
    | test e =>
      simp only [valid, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at ok
      rw [count, choices, tests, List.toFinset_cons]
      split
      · next h =>
        rw [ih ok.2 nd]
        congr 1
        ext m
        simp only [mem_sol, forall_mem_insert, meet_hits.mp h, true_or, true_and]
      · next h =>
        symm
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro m hm
        obtain ⟨hs,_,_,hr⟩ := mem_sol.mp hm
        rcases hr e (mem_insert_self _ _) with he|⟨b,hb,hbe⟩
        · exact h (meet_hits.mpr he)
        · have h1 := ok.1 b (List.mem_toFinset.mp (hs hb))
          rw [meet_hits.mpr (hits_symm hbe)] at h1
          contradiction

theorem certify (es : List ℕ) (n : ℕ)
    (hc : choices (schedule [] es) = es)
    (ht : (tests (schedule [] es)).toFinset = es.toFinset)
    (hv : valid (schedule [] es) = true)
    (hn : es.Nodup) (he : es.all (fun e => meet e e) = true)
    (h : count 0 (schedule [] es) = n) : zeta es.toFinset = n := by
  have nd : (choices (schedule [] es)).Nodup := hc.symm ▸ hn
  have ne : ∀ a ∈ es.toFinset, Hits a a :=
    fun a ha => meet_hits.mp (List.all_eq_true.mp he a (List.mem_toFinset.mp ha))
  rw [count_eq _ hv nd, hc, ht] at h
  rw [zeta_eq ne,h]

inductive Letter where
  | alpha | beta | gamma
open Letter

def edge (a b : ℕ) : ℕ := (1 <<< a) ||| (1 <<< b)

theorem edge_vertices (a b i : ℕ) :
    (edge a b).testBit i = true ↔ a = i ∨ b = i := by
  simp [edge, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- Left rung, top and bottom paths. Each right rung belongs to the next block. -/
def block (h i : ℕ) (t : Letter) : List ℕ :=
  let j := (i+1)%h
  let x := 2*h+2*i
  let y := x+1
  edge i (i+h) :: match t with
  | alpha => [edge i x, edge x j, edge (i+h) y, edge y (j+h)]
  | beta  => [edge i j, edge (i+h) x, edge x y, edge y (j+h)]
  | gamma => [edge (i+h) (j+h), edge i x, edge x y, edge y j]

def ring (h : ℕ) (w : ℕ → Letter) : List ℕ :=
  (List.range h).flatMap fun i => block h i (w i)

def F (h : ℕ) (w : ℕ → Letter) := (ring h w).toFinset

def mixed (i : ℕ) := if i < 3 then beta else gamma
def helical (_ : ℕ) := beta

set_option maxHeartbeats 0 in
theorem mixed_count : zeta (F 5 mixed) = 814 := by
  apply certify (ring 5 mixed)
  all_goals decide +kernel

set_option maxHeartbeats 0 in
theorem helical_count : zeta (F 5 helical) = 826 := by
  apply certify (ring 5 helical)
  all_goals decide +kernel

theorem counterexample : zeta (F 5 mixed) < zeta (F 5 helical) := by
  rw [mixed_count, helical_count]
  decide

theorem refutation :
    ¬ ∀ h : ℕ, 5 ≤ h → ∀ w : ℕ → Letter, zeta (F h helical) ≤ zeta (F h w) :=
  fun H => Nat.not_le.mpr counterexample (H 5 (by decide) mixed)

#print axioms edge_vertices
#print axioms mixed_count
#print axioms helical_count
#print axioms refutation
end Five
