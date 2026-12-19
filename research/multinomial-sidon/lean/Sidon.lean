import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Card

namespace Huber

def coefficient (n x : ℕ) : Prop :=
  ∃ p : List ℕ, p.sum = n ∧ (∀ i ∈ p, 0 < i) ∧ p.Pairwise (· ≥ ·) ∧
    x = n.factorial / (p.map Nat.factorial).prod

def sidon (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A,
    x ≤ y → u ≤ v → x + y = u + v → x = u ∧ y = v

def lower (n k : ℕ) : Prop :=
  ∃ A : Finset ℕ, A.card = k ∧ (∀ x ∈ A, coefficient n x) ∧ sidon A

def adjacent (r : ℕ → ℕ → Bool) : List ℕ → Bool
  | x :: y :: t => r x y && adjacent r (y :: t)
  | _ => true

theorem chain {r : ℕ → ℕ → Bool} {R : ℕ → ℕ → Prop}
    (imp : ∀ x y, r x y = true → R x y) (l : List ℕ) (h : adjacent r l = true) :
    l.IsChain R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [adjacent, Bool.and_eq_true] at h
      exact List.isChain_cons_cons.mpr ⟨imp _ _ h.1, ih h.2⟩

def ascending (l : List ℕ) := adjacent (fun x y => decide (x < y)) l

theorem distinct {l : List ℕ} (h : ascending l = true) : l.Nodup :=
  (chain (R := (· < ·)) (fun _ _ e => of_decide_eq_true e) l h).pairwise.nodup

def valid (n : ℕ) (w : ℕ × List ℕ) : Bool :=
  decide (w.2.sum = n) && w.2.all (fun i => decide (0 < i)) &&
  adjacent (fun x y => decide (x ≥ y)) w.2 &&
  decide (w.1 = n.factorial / (w.2.map Nat.factorial).prod)

theorem member {n : ℕ} {w : ℕ × List ℕ} (h : valid n w = true) : coefficient n w.1 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨w.2, h.1.1.1, h.1.1.2,
    (chain (R := (· ≥ ·)) (fun _ _ e => of_decide_eq_true e) _ h.1.2).pairwise, h.2⟩

def pairs (l : List ℕ) : List (ℕ × ℕ) :=
  l.flatMap fun x => (l.filter (fun y => decide (x ≤ y))).map (fun y => (x,y))

theorem contains {l : List ℕ} {x y : ℕ} (hx : x ∈ l.toFinset) (hy : y ∈ l.toFinset)
    (h : x ≤ y) : (x,y) ∈ pairs l :=
  List.mem_flatMap.mpr ⟨x, List.mem_toFinset.mp hx,
    List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_toFinset.mp hy,
      decide_eq_true h⟩, rfl⟩⟩

def sums (l : List ℕ) := (pairs l).map (fun p => p.1 + p.2)
-- A fuel limit can only leave rows unsorted. It never changes their multiset.
def combine : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | k+1, x::xs, y::ys =>
    if x ≤ y then x :: combine k xs (y::ys) else y :: combine k (x::xs) ys

theorem combine_perm (k : ℕ) (l r : List ℕ) :
    (combine k l r).Perm (l ++ r) := by
  induction k generalizing l r with
  | zero => rw [combine]
  | succ k ih =>
    cases l with
    | nil => simp [combine]
    | cons x xs =>
      cases r with
      | nil => simp [combine]
      | cons y ys =>
        rw [combine]
        split
        · exact List.Perm.cons _ (ih _ _)
        · exact List.perm_cons_append_cons _ (ih _ _)

def pass : List (List ℕ) → List (List ℕ)
  | a::b::l => combine 15000 a b :: pass l
  | l => l

theorem pass_perm (l : List (List ℕ)) : (pass l).flatten.Perm l.flatten := by
  induction l using pass.induct with
  | case1 a b l ih =>
    rw [pass, List.flatten_cons, List.flatten_cons, List.flatten_cons, ← List.append_assoc]
    exact (combine_perm ..).append ih
  | case2 l h => rw [pass]; exact h

def collect : ℕ → List (List ℕ) → List ℕ
  | 0, l => l.flatten
  | k+1, l => collect k (pass l)

theorem collect_perm (k : ℕ) (l : List (List ℕ)) : (collect k l).Perm l.flatten := by
  induction k generalizing l with
  | zero => exact List.Perm.refl _
  | succ k ih => exact (ih _).trans (pass_perm l)

def rows (l : List ℕ) :=
  l.map fun x => (l.filter (fun y => decide (x ≤ y))).map (fun y => x+y)

theorem flatten_rows (l : List ℕ) : (rows l).flatten = sums l := by
  simp [rows, sums, pairs, List.flatMap_def, Function.comp_def]

def checkSums (l : List ℕ) := ascending (collect 8 (rows l))

theorem sidon_of_check {l : List ℕ} (h : checkSums l = true) : sidon l.toFinset := by
  have d : (sums l).Nodup :=
    by
      rw [← flatten_rows]
      exact (collect_perm 8 _).nodup_iff.mp (distinct h)
  intro x hx y hy u hu v hv xy uv eq
  exact Prod.mk.inj (List.inj_on_of_nodup_map d (contains hx hy xy) (contains hu hv uv) eq)

theorem certify {n k : ℕ} (ws : List (ℕ × List ℕ))
    (size : (ws.map Prod.fst).length = k) (elts : ws.all (valid n) = true)
    (ord : ascending (ws.map Prod.fst) = true) (s : checkSums (ws.map Prod.fst) = true) :
    lower n k := by
  refine ⟨(ws.map Prod.fst).toFinset, (List.toFinset_card_of_nodup (distinct ord)).trans size,
    ?_, sidon_of_check s⟩
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact member (List.all_eq_true.mp elts w hw)

end Huber
