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
