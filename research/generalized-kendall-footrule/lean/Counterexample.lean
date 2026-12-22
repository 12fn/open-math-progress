import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.List.FinRange

/- Unit item weights and identity position coordinates. Compute twice the
   symmetrized footrule so that all comparisons are exact over integers. -/
namespace Ranking

abbrev Item := Fin 6
abbrev Table (n : ℕ) := Fin n → Fin n → ℕ
variable {n : ℕ}
def items (n : ℕ) := List.finRange n

def rank (i : Item) : Item :=
  match i.val with
  | 0 => 5
  | 1 => 2
  | 2 => 1
  | 3 => 4
  | 4 => 3
  | _ => 0

theorem twice : ∀ i, rank (rank i) = i := by decide +kernel

def σ : Equiv.Perm Item :=
  ⟨rank, rank, twice, twice⟩

def dist (i j : Item) : ℕ :=
  if i = j then 0 else if i.val % 2 = j.val % 2 then 1 else 101

def MetricLaws (d : Table n) : Prop :=
  (∀ i j, d i j = 0 ↔ i = j) ∧
  (∀ i j, d i j = d j i) ∧
  (∀ i j k, d i k ≤ d i j + d j k)

theorem metric : MetricLaws dist := by
  unfold MetricLaws
  decide +kernel

def delta (j : Item) : ℕ := if j.val = 0 then 2 else 1
def pos (i : Item) : ℕ := if i.val = 0 then 1 else
  ((items 6).map fun j => if j < i then delta j else 0).sum

theorem coordinates : ∀ i, pos i = i.val + 1 := by decide +kernel

def kendall (s : Equiv.Perm (Fin n)) (d : Table n) : ℕ :=
  ((items n).map fun i =>
    ((items n).map fun j => if i < j ∧ s i > s j then d i j else 0).sum).sum

def signed (s : Equiv.Perm (Fin n)) (d : Table n) (i : Fin n) : ℤ :=
  let a := ((items n).map fun j => if j ≤ i then d i j else 0).sum
  let b := ((items n).map fun j => if s j ≤ s i then d i j else 0).sum
  (b : ℤ) - (a : ℤ)

def raw (s : Equiv.Perm (Fin n)) (d : Table n) : ℕ :=
  ((items n).map fun i => (signed s d i).natAbs).sum

def doubleFoot (s : Equiv.Perm (Fin n)) (d : Table n) : ℕ :=
  raw s d + raw s.symm d

theorem values :
    (items 6).map (signed σ dist) = [305, 1, -1, 1, -1, -305] ∧
    kendall σ dist = 711 ∧ raw σ dist = 614 ∧ raw σ.symm dist = 614 := by
  decide +kernel

theorem reversal :
    ∃ (s : Equiv.Perm Item) (d : Table 6), MetricLaws d ∧
      2 * kendall s d > doubleFoot s d := by
  refine ⟨σ, dist, metric, ?_⟩
  decide +kernel

/- Separate check of the opposite direction with fixed data in (10). -/
def rot : Equiv.Perm (Fin 5) :=
  let f := fun i : Fin 5 => i + 1
  let g := fun i : Fin 5 => i + 4
  have h : ∀ i, g (f i) = i := by unfold g f; decide +kernel
  have k : ∀ i, f (g i) = i := by unfold g f; decide +kernel
  ⟨f, g, h, k⟩

def star (i j : Fin 5) : ℕ :=
  if i = j then 0 else if i = 0 ∨ j = 0 then 101 else 1

theorem opposite : MetricLaws star ∧
    kendall rot star = 104 ∧ kendall rot.symm star = 404 ∧
    raw rot star = 208 ∧ raw rot.symm star = 808 ∧
    doubleFoot rot star > 6 * kendall rot star := by
  unfold MetricLaws
  decide +kernel

#print axioms opposite
#print axioms coordinates
#print axioms values
#print axioms reversal
end Ranking
