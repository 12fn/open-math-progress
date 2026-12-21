import Verify
import Mathlib.Data.Real.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

namespace Periodic

abbrev Circle := Set.Ico (0 : ℝ) 1
abbrev Point := Axis → Circle

def arc (a b x : Circle) : Prop :=
  (a < b ∧ a ≤ x ∧ x ≤ b) ∨ (b < a ∧ (a ≤ x ∨ x ≤ b))

def box (a b : Point) : Set Point := {x | ∀ j, arc (a j) (b j) (x j)}

def boxes : Set (Set Point) := {B | ∃ a b, (∀ j, a j ≠ b j) ∧ B = box a b}

def shatters (H : Set (Set Point)) (C : Set Point) : Prop :=
  ∀ S ⊆ C, ∃ B ∈ H, B ∩ C = S

noncomputable def grid (x : ℕ) (h : x < 2^6) : Circle :=
  ⟨(x : ℝ) / 64, div_nonneg (Nat.cast_nonneg _) (le_of_lt Nat.ofNat_pos),
    (div_lt_one (Nat.ofNat_pos : (0 : ℝ) < 64)).2
      (by exact_mod_cast (show x < 64 from h))⟩

theorem grid_lt {x y : ℕ} {hx : x < 2^6} {hy : y < 2^6} :
    grid x hx < grid y hy ↔ x < y := by
  change (x : ℝ) / 64 < (y : ℝ) / 64 ↔ x < y
  rw [div_lt_div_iff_of_pos_right Nat.ofNat_pos, Nat.cast_lt]

theorem grid_le {x y : ℕ} {hx : x < 2^6} {hy : y < 2^6} :
    grid x hx ≤ grid y hy ↔ x ≤ y := by
  rw [← not_lt, grid_lt, not_lt]

noncomputable def pt (i : Label) : Point := fun j => grid (coord i j) (coord_bound i j)

theorem injective_pt : Function.Injective pt := by
  intro i k e
  have eq := congrFun e (0 : Axis)
  have c := le_antisymm (grid_le.mp eq.le) (grid_le.mp eq.ge)
  unfold coord at c
  have hp : pos i 0 = pos k 0 := by omega
  apply Fin.ext
  rw [← (matching i 0).2, ← (matching k 0).2, hp]

noncomputable def startPt (m : ℕ) : Point := fun j => grid (read m (lo j))
  (by have := read_bound m (lo j); rwa [(cuts j).1] at this)
noncomputable def endPt (m : ℕ) : Point := fun j => grid (read m (hi j))
  (by have := read_bound m (hi j); rwa [(cuts j).2.1] at this)

variable {m : ℕ}

theorem legal (hm : m < width) (j : Axis) : startPt m j ≠ endPt m j := by
  obtain ⟨ha, hb, hd⟩ := cuts j
  have h : (distinct (lo j) (hi j)).testBit m = true := by rw [hd, ones_bit hm]
  simp only [distinct, Nat.testBit_or, Bool.or_eq_true, less_bit hm _ _ (ha.trans hb.symm),
             less_bit hm _ _ (hb.trans ha.symm)] at h
  rcases h with h | h
  · exact ne_of_lt (grid_lt.mpr h)
  · exact ne_of_gt (grid_lt.mpr h)

theorem membership (hm : m < width) (i : Label) (j : Axis) :
    (wire i j).testBit m = true ↔ arc (startPt m j) (endPt m j) (pt i j) := by
  obtain ⟨ha, hb, _⟩ := cuts j
  have hx := const_length 6 (coord i j)
  simp only [wire, hit, Nat.testBit_or, Nat.testBit_and, inv_bit hm, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    less_bit hm _ _ (ha.trans hb.symm), less_bit hm _ _ (hb.trans ha.symm),
    less_bit hm _ _ (hx.trans ha.symm), less_bit hm _ _ (hb.trans hx.symm),
    read_const hm _ _ (coord_bound i j), not_lt, arc, startPt, endPt, pt,
    grid_lt, grid_le, and_assoc]

theorem box_bit (hm : m < width) (i : Label) :
    pt i ∈ box (startPt m) (endPt m) ↔ (col 16 i.val).testBit m = true := by
  rw [← traces]
  change (∀ j, arc (startPt m j) (endPt m j) (pt i j)) ↔ _
  simp only [← membership hm i, traceCol, Nat.testBit_and, Bool.and_eq_true]
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two, and_assoc, and_assoc]
  rfl

theorem sixteen :
    ∃ C : Set Point, C.Finite ∧ C.ncard = 16 ∧ shatters boxes C := by
  have hcard : (Set.range pt).ncard = 16 :=
    (Set.ncard_range_of_injective injective_pt).trans (Nat.card_fin 16)
  refine ⟨Set.range pt, Set.finite_of_ncard_pos (by rw [hcard]; decide), hcard, ?_⟩
  intro S hS
  classical
  obtain ⟨m, hm, h⟩ := table 16 (fun k => if hk : k < 16 then decide (pt ⟨k,hk⟩ ∈ S) else false)
  have onSample (i : Label) : pt i ∈ box (startPt m) (endPt m) ↔ pt i ∈ S := by
    rw [box_bit hm, h i.val i.isLt]
    simp [i.isLt]
  refine ⟨box (startPt m) (endPt m), ⟨_, _, legal hm, rfl⟩, ?_⟩
  apply Set.ext
  intro x
  constructor
  · rintro ⟨hx, i, rfl⟩
    exact (onSample i).mp hx
  · intro hx
    obtain ⟨i, rfl⟩ := hS hx
    exact ⟨(onSample i).mpr hx, hS hx⟩

-- Supremum of finite shattered sizes, allowing infinity for general families.
noncomputable def VC (H : Set (Set Point)) : ℕ∞ :=
  ⨆ (C : Set Point) (_ : C.Finite) (_ : shatters H C), (C.ncard : ℕ∞)

theorem lower_bound : 16 ≤ VC boxes := by
  obtain ⟨C, hf, hc, hs⟩ := sixteen
  unfold VC
  refine le_iSup_of_le C (le_iSup_of_le hf (le_iSup_of_le hs ?_))
  rw [hc]
  exact le_rfl

#print axioms sixteen
#print axioms lower_bound
end Periodic
