import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.IntervalCases

namespace Fullerene

abbrev Map := Nat → List Nat

def corners (l : List Nat) := l.zip (l.rotate 1)

def turn (l : List Nat) (x y : Nat) : Prop := (x,y) ∈ corners l

def level (r : Map) (v : Nat) : Nat :=
  if (r v).length = 6 then v + 1 else 0

def Weight (r : Map) : Nat → Nat
  | 0 => 0
  | i+1 => Weight r i + (r i).length

structure Sphere (r : Map) (V N : Nat) : Prop where
  positive : 0 < V
  degrees : ∀ i < V, (r i).length = 5 ∨ (r i).length = 6
  simple : ∀ i < V, (r i).Nodup ∧ i ∉ r i ∧ ∀ j ∈ r i, j < V
  triangles : ∀ i < V, ∀ a b, turn (r i) a b → turn (r a) b i
  connected : ∀ P : Nat → Prop, P 0 → (∀ i < V, ∀ j ∈ r i, P i → P j) → ∀ i < V, P i
  incidence : Weight r V = 3 * N
  euler : 2 * V = N + 4

-- Unordered opposite pairs at a hexagonal face.
def pair (a b x y : Nat) : Prop := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def opposite (l : List Nat) (x y : Nat) : Prop :=
  match l with
  | [a,b,c,d,e,f] => pair a d x y ∨ pair b e x y ∨ pair c f x y
  | _ => False

-- A bi-infinite periodic straight walk, with no simplicity requirement.
def Railroad (r : Map) (V : Nat) : Prop :=
  ∃ f : ℤ → Nat, (∃ p : ℤ, 0 < p ∧ ∀ t, f (t + p) = f t) ∧
    ∀ t, f t < V ∧ opposite (r (f t)) (f (t-1)) (f (t+1))

def TightAt (N : Nat) : Prop := ∃ V r, Sphere r V N ∧ ¬Railroad r V

def below (r : Map) (i a b : Nat) : Prop :=
  level r a < i + 1 ∨ level r b < i + 1

def descent (r : Map) (i : Nat) : Prop :=
  match r i with
  | [a,b,c,d,e,f] => below r i a d ∧ below r i b e ∧ below r i c f
  | _ => True

def Valid (r : Map) (V i : Nat) : Prop :=
  ((r i).length = 5 ∨ (r i).length = 6) ∧
  (r i).Nodup ∧ i ∉ r i ∧ (∀ j ∈ r i, j < V) ∧
  (i+1 < V → i+1 ∈ r i) ∧
  (∀ p ∈ corners (r i), turn (r p.1) p.2 i) ∧ descent r i

instance (l : List Nat) (x y : Nat) : Decidable (turn l x y) := by unfold turn; infer_instance
instance (r : Map) (i a b : Nat) : Decidable (below r i a b) := by unfold below; infer_instance
instance (r : Map) (i : Nat) : Decidable (descent r i) := by
  unfold descent
  split <;> infer_instance
instance (r : Map) (V i : Nat) : Decidable (Valid r V i) := by unfold Valid; infer_instance


theorem opposite_length {l x y} (h : opposite l x y) : l.length = 6 := by
  unfold opposite at h
  split at h <;> simp_all

theorem lower {r i x y} (h : descent r i) (ho : opposite (r i) x y) :
    below r i x y := by
  unfold descent at h
  unfold opposite at ho
  split at ho
  · rename_i a b c d e f he
    rw [he] at h
    simp only [pair, below] at *
    rcases ho with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) |
       (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)) <;> tauto
  · contradiction

theorem certify {r V N} (pos : 0 < V) (hw : Weight r V = 3 * N)
    (he : 2 * V = N + 4) (val : ∀ i < V, Valid r V i) : TightAt N := by
  refine ⟨V, r, ⟨pos, fun i hi => (val i hi).1, ?_, ?_, ?_, hw, he⟩, ?_⟩
  · intro i hi
    obtain ⟨_, nd, ni, bd, _⟩ := val i hi
    exact ⟨nd, ni, bd⟩
  · intro i hi a b h
    exact (val i hi).2.2.2.2.2.1 (a,b) h
  · intro P base step i hi
    induction i with
    | zero => exact base
    | succ i ih =>
      have lt : i < V := by omega
      exact step i lt _ ((val i lt).2.2.2.2.1 hi) (ih lt)
  · rintro ⟨f, _, hf⟩
    classical
    have ex : ∃ n, ∃ t, f t = n := ⟨_, 0, rfl⟩
    obtain ⟨s, hs⟩ := Nat.find_spec ex
    have mn (t) : f s ≤ f t := hs ▸ Nat.find_min' ex (m := f t) ⟨t, rfl⟩
    have lo := lower (val (f s) (hf s).1).2.2.2.2.2.2 (hf s).2
    have len (t) := opposite_length (hf t).2
    simp only [below, level, len, if_true] at lo
    have h₁ := mn (s - 1)
    have h₂ := mn (s + 1)
    omega

-- p = m + 1 is the second pole.  The first is 0.
def R (p i : Nat) : List Nat :=
  if i = 0 then [5,4,3,2,1]
  else if i = 1 then [2,7,6,5,0]
  else if i ≤ 4 then [i+1,i+6,i+5,i-1,0]
  else if i = 5 then (if p = 11 then [6,10,4,0,1] else [6,11,10,4,0,1])
  else if i = p then [p-5,p-4,p-3,p-2,p-1]
  else if i = p-1 then [p-2,p-7,p-6,p-5,p]
  else if p-4 ≤ i then [i-1,i-6,i-5,i+1,p]
  else if i = p-5 then (if p = 11 then [p-6,p-10,p-4,p,p-1]
                       else [p-6,p-11,p-10,p-4,p,p-1])
  else if i = 6 then [7,12,11,5,1]
  else if i = p-6 then [i-1,i-6,i-5,i+1,i+5]
  else [i+1,i+6,i+5,i-1,i-6,i-5]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

set_option linter.unusedSimpArgs false
theorem r0 (p : Nat) : R p 0 = [5,4,3,2,1] := rfl
theorem r1 (p : Nat) : R p 1 = [2,7,6,5,0] := rfl
theorem r234 (p i : Nat) (l : 2 ≤ i) (u : i ≤ 4) :
    R p i = [i+1,i+6,i+5,i-1,0] := by unfold R; repeat' first | rfl | omega | split
theorem r5 (p : Nat) (h : 13 ≤ p) : R p 5 = [6,11,10,4,0,1] := by
  simp [R, show p ≠ 11 by omega]
theorem r6 (p : Nat) (h : 13 ≤ p) : R p 6 = [7,12,11,5,1] := by
  unfold R; repeat' first | rfl | omega | split
theorem mid (p i : Nat) (l : 7 ≤ i) (u : i+7 ≤ p) :
    R p i = [i+1,i+6,i+5,i-1,i-6,i-5] := by
  unfold R; repeat' first | rfl | omega | split
theorem s0 (p i : Nat) (h : 13 ≤ p) (a : i = p) :
    R p i = [p-5,p-4,p-3,p-2,p-1] := by unfold R; repeat' first | rfl | omega | split
theorem s1 (p i : Nat) (h : 13 ≤ p) (a : i = p-1) :
    R p i = [p-2,p-7,p-6,p-5,p] := by unfold R; repeat' first | rfl | omega | split
theorem s234 (p i : Nat) (h : 13 ≤ p) (l : p-4 ≤ i) (u : i ≤ p-2) :
    R p i = [i-1,i-6,i-5,i+1,p] := by unfold R; repeat' first | rfl | omega | split
theorem s5 (p i : Nat) (h : 13 ≤ p) (a : i = p-5) :
    R p i = [p-6,p-11,p-10,p-4,p,p-1] := by unfold R; repeat' first | rfl | omega | split
theorem s6 (p i : Nat) (h : 13 ≤ p) (a : i = p-6) :
    R p i = [i-1,i-6,i-5,i+1,i+5] := by unfold R; repeat' first | rfl | omega | split

end Fullerene
