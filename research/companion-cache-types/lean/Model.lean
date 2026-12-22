import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Companion
open Classical Function
noncomputable section

abbrev Ty (n : ℕ) := Fin (n+1)
abbrev Slot (n : ℕ) := Ty n ⊕ Fin n
abbrev Page (n : ℕ) (B : Type) := Ty n × B
abbrev Cache (n : ℕ) (B : Type) := Slot n → Option (Page n B)
variable {n : ℕ} {B : Type}

@[simp] theorem slots (n : ℕ) : Fintype.card (Slot n) = 2*n+1 := by
  simp [Slot, Ty]; omega

def fits (s : Slot n) (p : Page n B) : Prop :=
  ∀ i, s = .inl i → p.1 = i
def has (c : Cache n B) (p : Page n B) : Prop := ∃ s, c s = some p
def legal (c : Cache n B) : Prop := ∀ s p, c s = some p → fits s p
def unique (c : Cache n B) : Prop :=
  ∀ s t p, c s = some p → c t = some p → s = t
def empty : Cache n B := fun _ => none
def put (c : Cache n B) (s : Slot n) (p : Page n B) := update c s (some p)
@[simp] theorem here (c : Cache n B) (s : Slot n) (p : Page n B) :
    put c s p s = some p := update_self .. 
theorem away {s t : Slot n} (c : Cache n B) (p : Page n B) (h : t ≠ s) :
    put c s p t = c t := update_of_ne h .. 
theorem legal.put' {c : Cache n B} (l : legal c) {s : Slot n} {p : Page n B}
    (f : fits s p) : legal (put c s p) := by
  intro t q h
  by_cases e : t = s
  · subst t; simp at h; subst q; exact f
  · rw [away c p e] at h; exact l _ _ h
theorem unique.put' {c : Cache n B} (l : unique c) {s : Slot n} {p : Page n B}
    (m : ¬has c p) : unique (put c s p) := by
  intro i j q a b
  by_cases u : i = s <;> by_cases v : j = s
  · exact u.trans v.symm
  · rw [away c p v] at b; rw [u, here] at a
    exact (m ⟨j, b.trans a.symm⟩).elim
  · rw [away c p u] at a; rw [v, here] at b
    exact (m ⟨i, a.trans b.symm⟩).elim
  · exact l _ _ _ ((away c p u).symm.trans a) ((away c p v).symm.trans b)

-- Lists are newest first. The relational semantics allows all offline choices.
inductive Run : List (Page n B) → Cache n B → ℕ → Prop
| start : Run [] empty 0
| hit {xs c d p} : Run xs c d → has c p → Run (p::xs) c d
| miss {xs c d p s} : Run xs c d → ¬has c p → fits s p →
    Run (p::xs) (put c s p) (d+1)

theorem Run.legal' {xs : List (Page n B)} {c d} (r : Run xs c d) : legal c := by
  induction r with
  | start => simp [legal, empty]
  | hit _ _ ih => exact ih
  | miss _ _ f ih => exact ih.put' f

-- Memory can include the entire past, including hit requests.
structure Policy (n : ℕ) (B M : Type) where
  init : M
  hit : M → Cache n B → Page n B → M
  load : M → Cache n B → (p : Page n B) → {s // fits s p} × M

structure State (n : ℕ) (B M : Type) where
  c : Cache n B
  mem : M
  cost : ℕ

variable {M : Type}
def play (a : Policy n B M) : List (Page n B) → State n B M
| [] => ⟨empty, a.init, 0⟩
| p::xs =>
  let x := play a xs
  if has x.c p then ⟨x.c, a.hit x.mem x.c p, x.cost⟩
  else
    let y := a.load x.mem x.c p
    ⟨put x.c y.1.val p, y.2, x.cost + 1⟩

theorem play_run (a : Policy n B M) (xs : List (Page n B)) :
    Run xs (play a xs).c (play a xs).cost := by
  induction xs with
  | nil => exact Run.start
  | cons p xs ih =>
    rw [play]
    dsimp only
    split
    · exact .hit ih ‹_›
    · exact .miss ih ‹_› (a.load _ _ _).1.property
end
end Companion
