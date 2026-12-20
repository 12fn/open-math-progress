import Counting
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

namespace Marriage
noncomputable section
open Classical Finset
variable {n : Nat} (M W : Side n) (p q : Perm n)

/-- Basic comparisons at a vertex, including its incoming arc. -/
def Base (i : Fin n) (r : Perm n) : Prop :=
  (p i ≠ i → r i < r (p i)) ∧ (q.symm i ≠ i → r (q.symm i) < r i)

def Free (i j : Fin n) : Prop := i ≠ j ∧ p i ≠ j ∧ q j ≠ i

def Avoid (i j : Fin n) : Prop :=
  (W j i < W j j → ¬ M i j < M i (p i)) ∧
  (M i j < M i i → ¬ W j i < W j (q j))

theorem event_base (h : Event M W p q) (i : Fin n) : Base p q i (M i) := by
  constructor
  · intro ne
    have a := (h.2.1 i ne).1
    exact lt_of_le_of_ne (le_of_not_gt (fun b => h.1 i (p i) b a))
      ((M i).injective.ne (Ne.symm ne))
  · intro ne
    have e := (h.2.2 (q.symm i) (by rw [q.apply_symm_apply]; exact Ne.symm ne)).1
    rwa [q.apply_symm_apply] at e

theorem event_avoid (h : Event M W p q) (i j : Fin n) : Avoid M W p q i j := by
  constructor
  · intro a b
    by_cases ne : p i = i
    · rw [ne] at b
      exact h.1 i j b a
    · exact (not_lt_of_ge ((h.2.1 i ne).2 j a)) b
  · intro a b
    by_cases ne : q j = j
    · rw [ne] at b
      exact h.1 i j a b
    · exact (not_lt_of_ge ((h.2.2 j ne).2 i a)) b

theorem free_flip (i j : Fin n) : Free p q i j ↔ Free q p j i := by
  simp only [Free,ne_comm (a:=j) (b:=i),and_comm]

theorem from_base (b : ∀ j, Base q p j (W j))
    (a : ∀ i j, Free p q i j → Avoid M W p q i j) : Fits M W p := by
  intro i e
  have willing : W (p i) i < W (p i) (p i) := by
    have h := (b (p i)).2 (by rw [p.symm_apply_apply]; exact Ne.symm e)
    rwa [p.symm_apply_apply] at h
  refine ⟨willing,fun j w => ?_⟩
  by_cases g : p i = j
  · rw [g]
  have ij : i ≠ j := by intro eq; subst j; exact lt_irrefl _ w
  have qj : q j ≠ i := by
    intro eq
    have h := (b j).1 (by rw [eq]; exact ij)
    rw [eq] at h
    exact (not_lt_of_ge h.le) w
  exact le_of_not_gt ((a i j ⟨ij,g,qj⟩).1 w)

theorem event_iff :
    Event M W p q ↔ (∀ i, Base p q i (M i)) ∧ (∀ j, Base q p j (W j)) ∧
      (∀ i j, Free p q i j → Avoid M W p q i j) := by
  constructor
  · intro h
    exact ⟨event_base M W p q h,event_base W M q p ⟨swap M W h.1,h.2.2,h.2.1⟩,
      fun i j _ => event_avoid M W p q h i j⟩
  rintro ⟨bm,bw,a⟩
  refine ⟨?_,from_base M W p q bw a,from_base W M q p bm ?_⟩
  · intro i j x y
    change M i j < M i i at x
    change W j i < W j j at y
    have ij : i ≠ j := by intro e; subst j; exact lt_irrefl _ x
    have pi : p i ≠ j := by
      intro e
      have h := (bm i).1 (by rw [e]; exact Ne.symm ij)
      rw [e] at h
      exact (not_lt_of_ge h.le) x
    have qj : q j ≠ i := by
      intro e
      have h := (bw j).1 (by rw [e]; exact ij)
      rw [e] at h
      exact (not_lt_of_ge h.le) y
    apply (a i j ⟨ij,pi,qj⟩).1 y
    by_cases e : p i = i
    · rwa [e]
    · exact lt_trans x ((bm i).1 e)
  · intro j i f
    have h := a i j ((free_flip p q i j).mpr f)
    exact ⟨h.2,h.1⟩

def mark (i j : Fin n) (r : Perm n) (c : Fin 3) : Prop :=
  c = 0 ∨ (Free p q i j ∧ r j < r (p i) ∧ (c = 2 → r i < r j))

def signMark (c : Fin 3) : ℤ := if c = 1 then -1 else 1

theorem marked_pair (i j : Fin n) (bm : Base p q i (M i)) (bw : Base q p j (W j)) :
    ind (Free p q i j → Avoid M W p q i j) =
    ∑ c : Fin 3, signMark c * ind (mark p q i j (M i) c) * ind (mark q p j i (W j) c) := by
  have fm : M i i ≤ M i (p i) := by
    by_cases h : p i = i
    · rw [h]
    · exact ((bm.1 h).le)
  have fw : W j j ≤ W j (q j) := by
    by_cases h : q j = j
    · rw [h]
    · exact (bw.1 h).le
  rw [Fin.sum_univ_three]
  by_cases f : Free p q i j
  · have nm := (M i).injective.ne (Ne.symm f.1)
    have nw := (W j).injective.ne f.1
    have flip := (free_flip p q i j).mp f
    simp [mark,signMark,f,flip,ind,Avoid]
    split_ifs <;> first | rfl | omega
  · have flip := mt (free_flip p q i j).mpr f
    simp [mark,signMark,f,flip,ind]

abbrev Marks (n : Nat) := Fin n → Fin n → Fin 3
def flipMarks (z : Marks n) : Marks n := fun j i => z i j
def signAll (z : Marks n) : ℤ := ∏ i, ∏ j, signMark (z i j)
def oneList (i : Fin n) (r : Perm n) (z : Marks n) : ℤ :=
  ind (Base p q i r) * ∏ j, ind (mark p q i j r (z i j))

def oneSide (z : Marks n) : ℤ := ∏ i, oneList p q i (M i) z
def lists (z : Marks n) : ℤ := ∏ i, ∑ r : Perm n, oneList p q i r z

theorem ind_all {α : Type} [Fintype α] (P : α → Prop) :
    ind (∀ x, P x) = ∏ x, ind (P x) := by
  simp [ind, prod_boole]

theorem marking_identity :
    ind (Event M W p q) = ∑ z : Marks n,
      signAll z * oneSide M p q z * oneSide W q p (flipMarks z) := by
  rw [event_iff, and_ind,and_ind]
  by_cases bm : ∀ i, Base p q i (M i)
  case neg =>
    have bad (z : Marks n) : oneSide M p q z = 0 := by
      simp only [oneSide, oneList, prod_mul_distrib, ← ind_all]
      simp [ind,bm]
    simp [ind,bm,bad]
  by_cases bw : ∀ j, Base q p j (W j)
  case neg =>
    have bad (z : Marks n) : oneSide W q p z = 0 := by
      simp only [oneSide, oneList, prod_mul_distrib, ← ind_all]
      simp [ind,bw]
    simp [ind,bw,bad]
  let f := fun i j c => signMark c * ind (mark p q i j (M i) c) *
    ind (mark q p j i (W j) c)
  have both : ind (∀ i j, Free p q i j → Avoid M W p q i j) =
       ∑ z : Marks n, ∏ i, ∏ j, f i j (z i j) := by
    rw [ind_all]
    have inner (i : Fin n) :
        ind (∀ j, Free p q i j → Avoid M W p q i j) =
        ∑ a : Fin n → Fin 3, ∏ j, f i j (a j) := by
      rw [ind_all, ← Fintype.prod_sum]
      exact Fintype.prod_congr _ _ fun j => marked_pair M W p q i j (bm i) (bw j)
    simp only [inner]
    exact Fintype.prod_sum (fun i (a : Fin n → Fin 3) => ∏ j, f i j (a j))
  rw [both, show ind (∀ i, Base p q i (M i)) = 1 by exact if_pos bm,
    show ind (∀ j, Base q p j (W j)) = 1 by exact if_pos bw, one_mul,one_mul]
  refine Fintype.sum_congr _ _ fun z => ?_
  have okM (i) : ind (Base p q i (M i)) = 1 := if_pos (bm i)
  have okW (j) : ind (Base q p j (W j)) = 1 := if_pos (bw j)
  simp only [oneSide,oneList,okM,okW,one_mul,signAll,f,prod_mul_distrib,flipMarks]
  congr 1
  exact prod_comm

theorem sum_side (z : Marks n) : ∑ X : Side n, oneSide X p q z = lists p q z := by
  exact (Fintype.prod_sum (fun i (r : Perm n) => oneList p q i r z)).symm

theorem evaluate_event :
    eventCount p q = ∑ z : Marks n, signAll z * lists p q z * lists q p (flipMarks z) := by
  unfold eventCount
  simp only [marking_identity]
  have inner (X : Side n) : (∑ Y : Side n, ∑ z : Marks n,
      signAll z * oneSide X p q z * oneSide Y q p (flipMarks z)) =
      ∑ z : Marks n, signAll z * oneSide X p q z * lists q p (flipMarks z) := by
    rw [sum_comm]
    simp only [← mul_sum,sum_side]
  simp only [inner]
  rw [sum_comm]
  simp only [← sum_mul,← mul_sum,sum_side]

/-- General count by signed products of single-list counts. -/
theorem formula (n : Nat) :
    (census n : ℤ) = (n.factorial : ℤ) * ∑ pq : Perm n × Perm n,
      parity pq.1 * parity pq.2 *
        ∑ z : Marks n, signAll z * lists pq.1 pq.2 z * lists pq.2 pq.1 (flipMarks z) := by
  simp only [signed_census,evaluate_event]

#print axioms formula
end
end Marriage
