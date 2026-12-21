import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Abel

/-!
Signed boundaries for concatenating lists of normalized keys.
The first coordinate indexes a distance and the second is an integer start.
-/
namespace Shift

abbrev Key := ℕ × ℤ
abbrev Keys := List Key
abbrev Weight := ℕ → ℤ → ℤ

def move (p : ℕ) (T : Keys) : Keys := T.map fun k => (k.1, (p:ℤ) + k.2)

def rect (d p : ℕ) : Keys :=
  (List.range p).flatMap fun (t : ℕ) => (List.range d).map fun i => (i,(t:ℤ))

def wt (w : Weight) (a : ℤ) (T : Keys) : ℤ :=
  (T.map fun k => w k.1 (a+k.2)).sum

def Band (d p : ℕ) (P Q T : Keys) : Prop :=
  ∀ w a, wt w a T =
    wt w a (rect d p) + wt w (a+p) P - wt w (a+p) Q - wt w a P + wt w a Q

variable {d p q : ℕ} {P Q T U : Keys}

lemma wt_append (w : Weight) (a : ℤ) (S V : Keys) :
    wt w a (S ++ V) = wt w a S + wt w a V := by
  simp [wt]

lemma wt_move (w : Weight) (a : ℤ) (p : ℕ) (S : Keys) :
    wt w a (move p S) = wt w (a+p) S := by
  simp [wt, move, Function.comp_def, add_assoc]

lemma rect_add (d p q : ℕ) :
    rect d (p+q) = rect d p ++ move p (rect d q) := by
  simp only [rect, move, List.range_add, List.flatMap_append, List.flatMap_map,
    List.map_flatMap, List.map_map, Function.comp_def, Nat.cast_add]

lemma Band.join (h : Band d p P Q T) (g : Band d q P Q U) :
    Band d (p+q) P Q (T ++ move p U) := by
  intro w a
  rw [rect_add, wt_append, wt_append, wt_move, wt_move, h, g, Nat.cast_add]
  abel_nf

def copies (p : ℕ) (T : Keys) : ℕ → Keys
  | 0 => []
  | n+1 => copies p T n ++ move (p*n) T

lemma Band.copies (h : Band d p P Q T) (n : ℕ) :
    Band d (p*n) P Q (Shift.copies p T n) := by
  induction n with
  | zero =>
    intro w a
    simp [Shift.copies, rect, wt]
  | succ n ih =>
    rw [Nat.mul_succ, Shift.copies]
    exact ih.join h

def Periodic (w : Weight) (p : ℕ) := ∀ i x, w i (x+p) = w i x

lemma Band.close (h : Band d p P Q T) (w : Weight) (g : Periodic w p) :
    wt w 0 T = wt w 0 (rect d p) := by
  have turn (S : Keys) : wt w (0+p) S = wt w 0 S := by
    unfold wt
    congr 1
    apply List.map_congr_left
    intro k _
    rw [add_right_comm, g]
  rw [h, turn, turn]
  abel_nf

def leKey (i j : Key) : Bool :=
  if i.1 == j.1 then decide (i.2 ≤ j.2) else decide (i.1 < j.1)

def sortedKeys (L : Keys) := L.insertionSort (fun i j => leKey i j = true)

lemma sort_perm (S : Keys) : (sortedKeys S).Perm S :=
  List.perm_insertionSort (fun i j => leKey i j = true) S

lemma of_sort (h : sortedKeys (T ++ P ++ move p Q) =
                    sortedKeys (rect d p ++ Q ++ move p P)) :
    Band d p P Q T := by
  have perm : (T ++ P ++ move p Q).Perm (rect d p ++ Q ++ move p P) := by
    apply (sort_perm _).symm.trans
    rw [h]
    exact sort_perm _
  intro w a
  have v : wt w a (T ++ P ++ move p Q) = wt w a (rect d p ++ Q ++ move p P) :=
    (perm.map _).sum_eq
  simp only [wt_append, wt_move] at v
  calc
    _ = wt w a T + wt w a P + wt w (a+p) Q - wt w a P - wt w (a+p) Q := by abel
    _ = _ := by rw [v]; abel

abbrev Row := ℕ × ℕ × ℕ × ℤ

def keys (D : List ℕ) (o m : List ℤ) (r : Row) : Keys :=
  let (i,j,l,c) := r
  let u := o[i]?.getD 0 + m[i]?.getD 0 - m[j]?.getD 0
  let w := m[i]?.getD 0 - m[l]?.getD 0 -
    (if D[i]?.getD 0 + D[j]?.getD 0 = D[l]?.getD 0 then 0 else o[l]?.getD 0)
  [(i,c),(j,c+u),(l,c+w)]

def wrap (p : ℕ) (T : Keys) : Keys := T.map fun k => (k.1,k.2 % (p:ℤ))
def modWeight (p : ℕ) (w : Weight) : Weight := fun i x => w i (x % (p:ℤ))

lemma perMod (p : ℕ) (w : Weight) : Periodic (modWeight p w) p := by
  intro i x
  simp [modWeight]

/-- Equality against every integer weight on the keys modulo s. -/
def Exact (d s : ℕ) (T : Keys) : Prop :=
  ∀ w, wt (modWeight s w) 0 T = wt (modWeight s w) 0 (rect d s)

lemma single (h : sortedKeys (wrap p T) = sortedKeys (wrap p (rect d p))) :
    Exact d p T := by
  have perm : (wrap p T).Perm (wrap p (rect d p)) := by
    apply (sort_perm _).symm.trans
    rw [h]
    exact sort_perm _
  intro w
  have e : wt w 0 (wrap p T) = wt w 0 (wrap p (rect d p)) := (perm.map _).sum_eq
  simpa only [wt, wrap, List.map_map, Function.comp_def, zero_add, modWeight] using e

end Shift

namespace Shift
namespace nine.join
def D : List ℕ := [900, 901, 1200, 1201, 1501, 1801, 1802, 1803, 2401, 2402, 2403, 3002, 3003, 3302, 3303, 3603, 3903, 4203, 4204]
def o : List ℤ := [-3, 1, -4, 0, -1, -2, 2, 6, -4, 0, 4, -2, 2, -3, 1, 0, -1, -2, 2]
def m : List ℤ := [1, -1, 3, -1, 0, 1, -1, -3, 2, -1, -2, 0, -1, 2, 0, 0, 0, 0, -1]
def P : Keys := [(0, 0), (7, 0), (18, 2)]
def Q : Keys := [(3, -1), (12, -1), (13, -1), (14, -2), (15, -1)]
def rows3 : List Row := [
  (10, 0, 14, 2), (10, 0, 14, 0), (14, 0, 17, 2), (1, 8, 13, 2), (8, 1, 13, 1),
  (11, 1, 16, 2), (7, 2, 12, 1), (7, 2, 12, 2), (10, 2, 15, 1), (11, 3, 17, 0),
  (11, 3, 17, 1), (3, 12, 18, 1), (4, 5, 13, 2), (4, 9, 16, 0), (4, 9, 16, 1),
  (6, 5, 15, 1), (6, 5, 15, 2), (6, 9, 18, 0), (8, 7, 18, 2)]
def T3 := rows3.flatMap (keys D o m)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem band3 : Band 19 3 P Q T3 := by
  apply of_sort
  decide +kernel

def rows7 : List Row := [
  (0, 9, 13, 4), (9, 0, 13, 5), (0, 10, 14, 2), (10, 0, 14, 4), (10, 0, 14, 6),
  (10, 0, 14, 0), (14, 0, 17, 6), (1, 8, 13, 2), (1, 8, 13, 4), (1, 11, 16, 3),
  (1, 11, 16, 5), (1, 11, 16, 6), (1, 14, 18, 1), (1, 14, 18, 0), (7, 2, 12, 3),
  (7, 2, 12, 5), (7, 2, 12, 6), (7, 2, 12, 1), (10, 2, 15, 3), (10, 2, 15, 5),
  (10, 2, 15, 1), (3, 6, 12, 5), (3, 6, 12, 0), (6, 3, 12, 2), (3, 11, 17, 2),
  (11, 3, 17, 0), (11, 3, 17, 2), (11, 3, 17, 4), (4, 5, 13, 2), (5, 4, 13, 6),
  (5, 4, 13, 5), (4, 9, 16, 0), (4, 9, 16, 1), (4, 9, 16, 6), (9, 4, 16, 4),
  (5, 6, 15, 1), (5, 6, 15, 3), (5, 6, 15, 4), (5, 9, 17, 2), (6, 8, 17, 6),
  (8, 7, 18, 6), (8, 7, 18, 1), (8, 7, 18, 3), (8, 18, 18, 4)]
def T7 := rows7.flatMap (keys D o m) ++ [(15, 0)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem band7 : Band 19 7 P Q T7 := by
  apply of_sort
  decide +kernel

def chain (a b : ℕ) := copies 3 T3 a ++ move (3*a) (copies 7 T7 b)

theorem assembled (a b : ℕ) : Exact 19 (3*a+7*b) (chain a b) :=
  fun w => ((band3.copies a).join (band7.copies b)).close _ (perMod _ w)

theorem all_lengths (s : ℕ) (lo : 1 < s) (odd : s%2 = 1)
    (h5 : s ≠ 5) (h11 : s ≠ 11) :
    ∃ a : ℕ, 3*a+7*(s%3) = s ∧ Exact 19 s (chain a (s%3)) := by
  let a := (s-7*(s%3))/3
  have e : 3*a+7*(s%3) = s := by
    unfold a
    by_cases rem : s%3 = 1 <;> omega
  refine ⟨a,e,?_⟩
  have h := assembled a (s%3)
  rw [e] at h
  exact h

#print axioms all_lengths
end nine.join

namespace nine.five
def D : List ℕ := [601, 900, 1200, 1201, 1501, 1802, 1803, 1804, 2400, 2403, 2404, 3002, 3004, 3303, 3304, 3603, 3604, 4203, 4204]
def o : List ℤ := [2, -3, -4, 0, -1, 2, 6, 10, -8, 4, 8, -2, 6, 1, 5, 0, 4, -2, 2]
def m : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rows5 : List Row := [
  (9, 0, 12, 2), (9, 0, 12, 3), (0, 11, 15, 3), (0, 11, 15, 4), (0, 15, 18, 0),
  (1, 9, 13, 2), (1, 9, 13, 3), (1, 10, 14, 4), (10, 1, 14, 2), (1, 14, 18, 1),
  (7, 2, 12, 0), (7, 2, 12, 1), (2, 10, 16, 2), (2, 10, 16, 3), (2, 10, 16, 4),
  (3, 6, 12, 4), (3, 9, 16, 1), (3, 11, 17, 3), (11, 3, 17, 2), (11, 3, 17, 4),
  (4, 5, 13, 0), (4, 5, 13, 4), (5, 4, 13, 1), (6, 4, 14, 0), (6, 4, 14, 1),
  (5, 5, 16, 0), (8, 6, 17, 0), (8, 6, 17, 1), (7, 8, 18, 2), (7, 8, 18, 3),
  (7, 8, 18, 4)]
def T5 := rows5.flatMap (keys D o m) ++ [(15, 0), (15, 1)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem fixed : Exact 19 5 T5 := by
  apply single
  decide +kernel

#print axioms fixed
end nine.five

namespace nine.eleven
def D : List ℕ := [601, 900, 1200, 1201, 1501, 1802, 1803, 1804, 2400, 2403, 2404, 3002, 3004, 3303, 3304, 3603, 3604, 4203, 4204]
def o : List ℤ := [2, -3, -4, 0, -1, 2, 6, 10, -8, 4, 8, -2, 6, 1, 5, 0, 4, -2, 2]
def m : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rows11 : List Row := [
  (0, 9, 12, 0), (0, 9, 12, 9), (0, 9, 12, 10), (9, 0, 12, 3), (9, 0, 12, 8),
  (11, 0, 15, 4), (11, 0, 15, 5), (11, 0, 15, 6), (11, 0, 15, 7), (11, 0, 15, 8),
  (11, 0, 15, 10), (9, 1, 13, 7), (10, 1, 14, 1), (10, 1, 14, 2), (10, 1, 14, 4),
  (10, 1, 14, 5), (10, 1, 14, 6), (1, 13, 17, 4), (1, 13, 17, 5), (1, 13, 17, 6),
  (1, 13, 17, 7), (1, 13, 17, 8), (7, 2, 12, 2), (2, 9, 15, 2), (2, 9, 15, 3),
  (2, 9, 15, 9), (10, 2, 16, 0), (10, 2, 16, 3), (10, 2, 16, 7), (10, 2, 16, 8),
  (10, 2, 16, 9), (10, 2, 16, 10), (2, 12, 18, 10), (3, 6, 12, 1), (3, 6, 12, 4),
  (3, 6, 12, 5), (3, 6, 12, 7), (3, 9, 16, 6), (9, 3, 16, 4), (3, 11, 17, 0),
  (3, 11, 17, 2), (3, 11, 17, 3), (3, 11, 17, 9), (11, 3, 17, 1), (5, 4, 13, 0),
  (5, 4, 13, 6), (5, 4, 13, 8), (5, 4, 13, 9), (5, 4, 13, 10), (4, 6, 14, 7),
  (6, 4, 14, 0), (6, 4, 14, 3), (6, 4, 14, 8), (6, 4, 14, 9), (6, 4, 14, 10),
  (5, 5, 16, 1), (5, 5, 16, 2), (5, 5, 16, 5), (8, 6, 17, 10), (8, 7, 18, 0),
  (8, 7, 18, 1), (8, 7, 18, 2), (8, 7, 18, 3), (8, 7, 18, 4), (8, 7, 18, 5),
  (8, 7, 18, 6), (8, 7, 18, 7), (8, 7, 18, 8), (8, 7, 18, 9)]
def T11 := rows11.flatMap (keys D o m) ++ [(15, 0), (15, 1)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem fixed : Exact 19 11 T11 := by
  apply single
  decide +kernel

#print axioms fixed
end nine.eleven

namespace fifteen.join
def D : List ℕ := [1, 600, 601, 1202, 2403, 3004, 3605, 4206, 4207, 4806, 4807, 4808, 5407]
def o : List ℤ := [6, -5, 1, 2, -2, -1, 0, 1, 7, -4, 2, 8, -3]
def m : List ℤ := [-3, 2, 1, -1, 0, 1, 0, 1, -3, 3, 1, -3, 2]
def P : Keys := [(0, 2), (2, 2), (8, 1), (12, 0), (12, 1)]
def Q : Keys := [(10, -3), (12, -1)]
def rows3 : List Row := [
  (7, 0, 8, 0), (0, 9, 10, 1), (0, 10, 11, 0), (7, 1, 9, 2), (1, 8, 10, 0),
  (1, 11, 12, 1), (2, 5, 6, 1), (8, 2, 11, 2), (9, 2, 12, 2), (3, 4, 6, 1),
  (4, 3, 6, 1), (5, 3, 7, 1), (5, 4, 12, 0)]
def T3 := rows3.flatMap (keys D o m)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem band3 : Band 13 3 P Q T3 := by
  apply of_sort
  decide +kernel

def rows10 : List Row := [
  (0, 7, 8, 7), (7, 0, 8, 7), (0, 9, 10, 1), (9, 0, 10, 7), (9, 0, 10, 4),
  (9, 0, 10, 6), (0, 10, 11, 3), (0, 10, 11, 0), (0, 12, 12, 4), (12, 0, 12, 3),
  (1, 7, 9, 9), (1, 7, 9, 4), (7, 1, 9, 2), (1, 8, 10, 0), (1, 8, 10, 3),
  (8, 1, 10, 4), (1, 10, 12, 7), (1, 11, 12, 8), (1, 11, 12, 1), (1, 11, 12, 5),
  (2, 5, 6, 8), (5, 2, 6, 2), (5, 2, 6, 5), (5, 2, 6, 7), (2, 8, 11, 0),
  (2, 8, 11, 3), (8, 2, 11, 6), (8, 2, 11, 9), (8, 2, 11, 2), (9, 2, 12, 9),
  (3, 4, 6, 6), (3, 4, 6, 8), (4, 3, 6, 1), (4, 3, 6, 2), (4, 3, 6, 4),
  (5, 3, 7, 1), (5, 3, 7, 3), (5, 3, 7, 4), (5, 3, 7, 6), (5, 3, 7, 8),
  (4, 4, 9, 5), (4, 4, 9, 8), (5, 4, 12, 0)]
def T10 := rows10.flatMap (keys D o m) ++ [(6, 0)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem band10 : Band 13 10 P Q T10 := by
  apply of_sort
  decide +kernel

def chain (a b : ℕ) := copies 3 T3 a ++ move (3*a) (copies 10 T10 b)

theorem assembled (a b : ℕ) : Exact 13 (3*a+10*b) (chain a b) :=
  fun w => ((band3.copies a).join (band10.copies b)).close _ (perMod _ w)

theorem all_lengths (s : ℕ) (lo : 5 < s) (odd : s%2 = 1)
    (h7 : s ≠ 7) (h11 : s ≠ 11) (h17 : s ≠ 17) :
    ∃ a : ℕ, 3*a+10*(s%3) = s ∧ Exact 13 s (chain a (s%3)) := by
  let a := (s-10*(s%3))/3
  have e : 3*a+10*(s%3) = s := by
    unfold a
    by_cases rem : s%3 = 1 <;> omega
  refine ⟨a,e,?_⟩
  have h := assembled a (s%3)
  rw [e] at h
  exact h

#print axioms all_lengths
end fifteen.join

namespace fifteen.five
def D : List ℕ := [1, 600, 601, 1202, 2403, 3004, 3605, 4206, 4207, 4806, 4807, 4808, 5407]
def o : List ℤ := [6, -5, 1, 2, -2, -1, 0, 1, 7, -4, 2, 8, -3]
def m : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rows5 : List Row := [
  (7, 0, 8, 0), (7, 0, 8, 1), (0, 9, 10, 0), (0, 10, 11, 3), (12, 0, 12, 2),
  (1, 7, 9, 2), (7, 1, 9, 3), (8, 1, 10, 3), (1, 11, 12, 1), (11, 1, 12, 0),
  (4, 2, 5, 0), (4, 2, 5, 2), (2, 5, 6, 2), (8, 2, 11, 2), (8, 2, 11, 4),
  (4, 3, 6, 3), (4, 3, 6, 4), (3, 5, 7, 4), (3, 9, 10, 3), (9, 3, 10, 4),
  (4, 5, 12, 1)]
def T5 := rows5.flatMap (keys D o m) ++ [(6, 0), (6, 1)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem fixed : Exact 13 5 T5 := by
  apply single
  decide +kernel

#print axioms fixed
end fifteen.five

namespace fifteen.seven
def D : List ℕ := [1, 600, 601, 1202, 2403, 3004, 3605, 4206, 4207, 4806, 4807, 4808, 5407]
def o : List ℤ := [6, -5, 1, 2, -2, -1, 0, 1, 7, -4, 2, 8, -3]
def m : List ℤ := [-3, 3, 0, -1, 1, 1, 0, 0, -3, 1, -3, -3, 0]
def rows7 : List Row := [
  (7, 0, 8, 0), (7, 0, 8, 2), (0, 9, 10, 2), (9, 0, 10, 1), (0, 10, 11, 0),
  (10, 0, 11, 3), (12, 0, 12, 3), (7, 1, 9, 6), (8, 1, 10, 4), (8, 1, 10, 0),
  (8, 1, 10, 1), (11, 1, 12, 4), (11, 1, 12, 5), (11, 1, 12, 1), (2, 5, 6, 4),
  (2, 5, 6, 5), (5, 2, 6, 1), (8, 2, 11, 6), (8, 2, 11, 2), (2, 9, 12, 0),
  (2, 9, 12, 2), (4, 3, 6, 0), (4, 3, 6, 2), (4, 3, 6, 5), (3, 5, 7, 6),
  (5, 3, 7, 0), (5, 3, 7, 2), (5, 3, 7, 3), (4, 4, 9, 6), (4, 4, 9, 3)]
def T7 := rows7.flatMap (keys D o m) ++ [(6, 0)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem fixed : Exact 13 7 T7 := by
  apply single
  decide +kernel

#print axioms fixed
end fifteen.seven

namespace fifteen.eleven
def D : List ℕ := [1, 600, 601, 1201, 1202, 1802, 1803, 1804, 2404, 2405, 3005, 3605, 3606, 3607, 4207, 4208, 4807, 4808, 4809]
def o : List ℤ := [6, -5, 1, -4, 2, -3, 3, 9, 4, 10, 5, 0, 6, 12, 7, 13, 2, 8, 14]
def m : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rows11 : List Row := [
  (0, 14, 15, 8), (14, 0, 15, 6), (14, 0, 15, 10), (16, 0, 17, 3), (0, 17, 18, 0),
  (0, 17, 18, 1), (0, 17, 18, 3), (0, 17, 18, 4), (0, 17, 18, 7), (0, 17, 18, 9),
  (0, 17, 18, 10), (1, 14, 16, 1), (1, 14, 16, 6), (1, 14, 16, 10), (14, 1, 16, 0),
  (14, 1, 16, 2), (14, 1, 16, 4), (14, 1, 16, 8), (14, 1, 16, 9), (1, 15, 17, 8),
  (15, 1, 17, 0), (15, 1, 17, 1), (2, 8, 10, 1), (2, 8, 10, 3), (8, 2, 10, 5),
  (8, 2, 10, 6), (8, 2, 10, 7), (8, 2, 10, 9), (13, 2, 15, 4), (2, 15, 18, 6),
  (2, 15, 18, 8), (15, 2, 18, 2), (15, 2, 18, 5), (3, 7, 10, 8), (3, 8, 11, 4),
  (3, 8, 11, 5), (8, 3, 11, 3), (8, 3, 11, 8), (8, 3, 11, 10), (3, 9, 12, 2),
  (3, 9, 12, 10), (9, 3, 12, 1), (9, 3, 12, 7), (16, 3, 16, 7), (4, 6, 10, 10),
  (6, 4, 10, 0), (6, 4, 10, 2), (6, 4, 10, 4), (4, 9, 13, 0), (4, 9, 13, 1),
  (4, 9, 13, 2), (4, 9, 13, 6), (4, 9, 13, 8), (4, 9, 13, 9), (9, 4, 13, 5),
  (5, 6, 11, 2), (6, 5, 11, 6), (6, 5, 11, 7), (6, 5, 11, 9), (5, 7, 12, 0),
  (5, 7, 12, 3), (5, 7, 12, 4), (5, 7, 12, 5), (5, 7, 12, 6), (5, 7, 12, 8),
  (7, 5, 12, 9), (6, 7, 13, 3), (7, 6, 13, 7), (7, 6, 13, 10)]
def T11 := rows11.flatMap (keys D o m) ++ [(11, 0), (11, 1)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem fixed : Exact 19 11 T11 := by
  apply single
  decide +kernel

#print axioms fixed
end fifteen.eleven

namespace fifteen.seventeen
def D : List ℕ := [1, 600, 601, 1202, 2403, 3004, 3605, 4206, 4207, 4806, 4807, 4808, 5407]
def o : List ℤ := [6, -5, 1, 2, -2, -1, 0, 1, 7, -4, 2, 8, -3]
def m : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rows17 : List Row := [
  (0, 7, 8, 6), (7, 0, 8, 2), (7, 0, 8, 8), (7, 0, 8, 10), (0, 9, 10, 7),
  (0, 9, 10, 10), (0, 9, 10, 15), (9, 0, 10, 0), (9, 0, 10, 1), (9, 0, 10, 5),
  (9, 0, 10, 6), (9, 0, 10, 8), (9, 0, 10, 9), (9, 0, 10, 12), (12, 0, 12, 2),
  (12, 0, 12, 3), (12, 0, 12, 15), (1, 7, 9, 10), (7, 1, 9, 14), (1, 8, 10, 2),
  (8, 1, 10, 4), (8, 1, 10, 13), (8, 1, 10, 16), (1, 10, 12, 8), (10, 1, 12, 11),
  (10, 1, 12, 14), (1, 11, 12, 7), (11, 1, 12, 1), (11, 1, 12, 4), (11, 1, 12, 6),
  (11, 1, 12, 9), (11, 1, 12, 10), (11, 1, 12, 13), (11, 1, 12, 14), (2, 5, 6, 3),
  (2, 5, 6, 9), (2, 5, 6, 11), (2, 5, 6, 13), (2, 5, 6, 15), (5, 2, 6, 7),
  (5, 2, 6, 8), (2, 6, 7, 4), (2, 8, 11, 0), (2, 8, 11, 8), (2, 8, 11, 16),
  (8, 2, 11, 3), (8, 2, 11, 5), (8, 2, 11, 7), (8, 2, 11, 11), (8, 2, 11, 12),
  (8, 2, 11, 15), (3, 4, 6, 2), (3, 4, 6, 4), (3, 4, 6, 6), (4, 3, 6, 10),
  (4, 3, 6, 12), (4, 3, 6, 14), (4, 3, 6, 16), (3, 5, 7, 0), (3, 5, 7, 1),
  (3, 5, 7, 3), (3, 5, 7, 7), (3, 5, 7, 9), (3, 5, 7, 11), (3, 5, 7, 13),
  (3, 5, 7, 15), (3, 5, 7, 16), (5, 3, 7, 6), (4, 4, 9, 2), (4, 4, 9, 3),
  (4, 4, 9, 7), (4, 4, 9, 11), (4, 4, 9, 15)]
def T17 := rows17.flatMap (keys D o m) ++ [(6, 0), (6, 1)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem fixed : Exact 13 17 T17 := by
  apply single
  decide +kernel

#print axioms fixed
end fifteen.seventeen

end Shift
