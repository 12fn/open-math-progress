import Moves
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring

namespace Dice
abbrev Turn := Pt × Pt
abbrev Face := Finset Pt

/-- Each pair points to the destination hub and the unused third corner,
respectively, in coordinates based at the departing hub. -/
def dirs : List Turn :=
  [((1,0),(0,1)), ((1,0),(1,-1)),
   ((0,1),(-1,1)), ((0,1),(1,0)),
   ((-1,1),(-1,0)), ((-1,1),(0,1)),
   ((-1,0),(0,-1)), ((-1,0),(-1,1)),
   ((0,-1),(1,-1)), ((0,-1),(-1,0)),
   ((1,-1),(1,0)), ((1,-1),(0,-1))]

def both (f : Pt → Pt) (d : Turn) : Turn := (f d.1, f d.2)

def fan (x : Pt) := dirs.map (both (x + ·))

def triangle (x : Pt) (d : Turn) : Face := {x, d.1, d.2}

/-- Exact recursion through the incidence graph. H and U store earlier hubs
(excluding the current hub) and all face vertices already visited. -/
def term (next : Pt → Finset Pt → Finset Face → Nat)
    (x : Pt) (H : Finset Pt) (U : Finset Face) (d : Turn) : Nat :=
  if d.1 ∈ H ∨ triangle x d ∈ U then 0
  else next d.1 (insert x H) (insert (triangle x d) U)

def count : Nat → Pt → Finset Pt → Finset Face → Nat
  | 0, _, _, _ => 1
  | n+1, x, H, U => ((fan x).map (term (count n) x H U)).sum

/-- Number of 2n-edge walks starting at the origin hub. -/
def evenCount (n : Nat) := count n 0 ∅ ∅

def Chart (f : Pt → Pt) : Prop :=
  ∀ x, (fan (f x)).Perm ((fan x).map (both f))

def lin (d : Turn) (x : Pt) : Pt :=
  (x.1*d.1.1 + x.2*d.2.1, x.1*d.1.2 + x.2*d.2.2)

/-- From coordinates after the turn to coordinates before it. -/
def recenter (d : Turn) (x : Pt) : Pt := d.1 + lin d x

def B : Pt := (-1,0)
def C : Pt := (-1,1)

@[simp] theorem rec_zero (d : Turn) : recenter d 0 = d.1 := by
  simp [recenter, lin]
@[simp] theorem rec_back (d : Turn) : recenter d B = 0 := by
  ext <;> simp [recenter, lin, B]
@[simp] theorem rec_third (d : Turn) : recenter d C = d.2 := by
  ext <;> simp [recenter, lin, C]

theorem rec_add (d : Turn) (x y : Pt) :
    recenter d (x+y) = recenter d x + lin d y := by
  ext <;> simp only [recenter, lin, Prod.fst_add, Prod.snd_add] <;> ring

theorem preserves : dirs.all (fun d => decide (dirs.Perm (dirs.map (both (lin d))))) := by
  decide +kernel

theorem rechart {d : Turn} (hd : d ∈ dirs) : Chart (recenter d) := by
  intro x
  have h := of_decide_eq_true (List.all_eq_true.mp preserves d hd)
  refine (h.map (both (recenter d x + ·))).trans ?_
  rw [List.map_map, fan, List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro i _
  simp [both, rec_add]

theorem Chart.comp {f g : Pt → Pt} (hf : Chart f) (hg : Chart g) :
    Chart (f ∘ g) := by
  intro x
  refine (hf (g x)).trans (((hg x).map (both f)).trans ?_)
  rw [List.map_map]
  exact List.Perm.refl _

theorem shift_chart (x : Pt) : Chart (x + ·) := by
  intro y
  unfold fan
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro i _
  simp [both, add_assoc]

theorem in_chart (n : Nat) {f : Pt → Pt} (hf : Chart f)
    (H : Finset Pt) (U : Finset Face) :
    count (n+1) (f 0) H U =
    (dirs.map (fun d => term (count n) (f 0) H U (both f d))).sum := by
  rw [count, ((hf 0).map _).sum_eq, fan, List.map_map, List.map_map]
  simp [Function.comp_def, both]

def Move.turn (m : Move) : Turn := (pt m.dst, pt m.third)
def extras : List Turn := [(B,(0,-1)), (B,C), (C,B)]

theorem split_fan : dirs.Perm (extras ++ moves.map Move.turn) := by decide +kernel

theorem move_mem {m : Move} (h : m ∈ moves) : m.turn ∈ dirs :=
  split_fan.mem_iff.mpr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,h,rfl⟩)))

theorem board_zero : pt 126 = 0 := by decide +kernel

/- Correctness of every lookup used for changing coordinates. -/
set_option maxHeartbeats 2000000 in
theorem lookup_valid :
    moves.all (fun m => (List.range 126).all (fun j =>
      decide (m.pre j > 126 ∨ pt (m.pre j) = recenter m.turn (pt j)))) := by
  decide +kernel

theorem lookup_eq {m : Move} (hm : m ∈ moves) {j : Nat} (hj : j < 126)
    (h : m.pre j ≤ 126) : pt (m.pre j) = recenter m.turn (pt j) :=
  (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp lookup_valid m hm)
    j (List.mem_range.mpr hj))).resolve_left (not_lt.mpr h)

end Dice
