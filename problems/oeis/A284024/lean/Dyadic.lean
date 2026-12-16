import Mathlib

/-!
# A284024: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 782', based on the 5-celled von Neumann neighborhood.

Source: https://oeis.org/A284024
Credit: @clementtrecourt

The conjectures listed in the entry, all stated below as one conjunction:
* a(n) = a(n-1) - a(n-2) + a(n-3) + 100000000*a(n-8) - 100000000*a(n-9) + 100000000*a(n-10) - 100000000*a(n-11) for n > 32.
* G.f.: (1000000000000*x^32 + 1010000000000*x^30 + 10000000000*x^28 + 101000000000*x^27 - 10000000000*x^26 + 99000000000*x^25 - 1000100010000*x^24 - 101000000000*x^23 - 990100010100*x^22 - 101000000000*x^21 - 9900000100*x^20 - 1010*x^19 - 9999999900*x^18 + 989999010*x^17 - 99990000*x^16 - 98990*x^15 - 990100*x^14 - 100000*x^13 - 10000*x^12 - 9900010*x^11 - 10000*x^10 + 9999990*x^9 + 100*x^8 + 9999010*x^7 + 1010000*x^6 + 101000*x^5 + 10000*x^4 + 1000*x^3 + 101*x^2 + 10*x + 1)/(100000000*x^11 - 100000000*x^10 + 100000000*x^9 - 100000000*x^8 - x^3 + x^2 - x + 1).

Conventions (as in Wolfram's numbering and the OEIS program): the automaton runs on the integer lattice ℤ², starting from one ON cell at (0, 0) on an all-OFF background, and the rule is applied to every cell, including the background, at each step (the OEIS program runs on a torus large enough that wrap-around never reaches the counted square). The rule and the initial state are invariant under the symmetries of the square, so every state is too; the half-axis or half-diagonal named in the entry is read along the cells listed below.
Offset 0: a(n) is the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0).
The definition below reproduces every term listed in the OEIS entry. Each formula was checked against the automaton for every n up to 100.
-/

namespace OMA.S_oeis_a284024

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- The number of ON cells in the square `[-t, t] × [-t, t]` after `t` steps. -/
def onCount (code t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    if cell code t ((i : ℤ) - t) ((j : ℤ) - t) then 1 else 0

/-- A284024(n): the number whose decimal digits (each 0 or 1), from most to least significant, are the states after n steps of the cells (-n, 0), (-n + 1, 0), ..., (0, 0). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if cell 782 n ((k : ℤ) - n) 0 then (10 : ℤ) ^ (n - k) else 0


end OMA.S_oeis_a284024

namespace A284024Work
open OMA.S_oeis_a284024

def update (c e w n s : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

theorem update_eq (c e w n s : Bool) :
    update c e w n s =
      (decide (e.toNat + w.toNat + n.toNat + s.toNat = 1) ||
       decide (e.toNat + w.toNat + n.toNat + s.toNat = 4) ||
       (c && decide (e.toNat + w.toNat + n.toNat + s.toNat = 0))) := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

theorem update_idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

theorem update_isolated (c : Bool) : update c false false false false = c := by
  cases c <;> rfl

theorem cell_step (t : ℕ) (i j : ℤ) :
    cell 782 (t+1) i j = update (cell 782 t i j) (cell 782 t (i+1) j)
      (cell 782 t (i-1) j) (cell 782 t i (j+1)) (cell 782 t i (j-1)) := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a284024.R1.lean (via LTS Wiki)
theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [cell_step, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), update_isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [cell_step (t + 1), he, hw, hn, hs, cell_step t i j, update_idempotent]

/-- An ON cell in the inactive parity has zero, one, or four ON neighbours. -/
theorem inactive_on_count (t : ℕ) (i j : ℤ)
    (hphase : ((t : ℤ) - i - j) % 2 = 0)
    (hon : cell 782 t i j = true) :
    let s := (cell 782 t (i+1) j).toNat + (cell 782 t (i-1) j).toNat +
      (cell 782 t i (j+1)).toNat + (cell 782 t i (j-1)).toNat
    s = 0 ∨ s = 1 ∨ s = 4 := by
  have h := paired t i j hphase
  rw [cell_step, hon] at h
  generalize cell 782 t (i+1) j = e at *
  generalize cell 782 t (i-1) j = w at *
  generalize cell 782 t i (j+1) = n at *
  generalize cell 782 t i (j-1) = s at *
  cases e <;> cases w <;> cases n <;> cases s <;> norm_num [update_eq] at *

/-- An OFF cell in the inactive parity cannot have one or four ON neighbours. -/
theorem inactive_off_count (t : ℕ) (i j : ℤ)
    (hphase : ((t : ℤ) - i - j) % 2 = 0)
    (hoff : cell 782 t i j = false) :
    let s := (cell 782 t (i+1) j).toNat + (cell 782 t (i-1) j).toNat +
      (cell 782 t i (j+1)).toNat + (cell 782 t i (j-1)).toNat
    s = 0 ∨ s = 2 ∨ s = 3 := by
  have h := paired t i j hphase
  rw [cell_step, hoff] at h
  generalize cell 782 t (i+1) j = e at *
  generalize cell 782 t (i-1) j = w at *
  generalize cell 782 t i (j+1) = n at *
  generalize cell 782 t i (j-1) = s at *
  cases e <;> cases w <;> cases n <;> cases s <;> norm_num [update_eq] at *

/-- A stationary comparison configuration: the odd-by-odd lattice and the origin. -/
def stalled (i j : ℤ) : Bool := decide ((i = 0 ∧ j = 0) ∨ (i % 2 = 1 ∧ j % 2 = 1))

private theorem coordinate_cases (i : ℤ) :
    i = 0 ∨ i = 1 ∨ i = -1 ∨
    (i % 2 = 0 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0) ∨
    (i % 2 = 1 ∧ i ≠ 0 ∧ i + 1 ≠ 0 ∧ i - 1 ≠ 0) := by omega

theorem stalled_fixed (i j : ℤ) :
    update (stalled i j) (stalled (i+1) j) (stalled (i-1) j)
      (stalled i (j+1)) (stalled i (j-1)) = stalled i j := by
  have hp (x : ℤ) : (x+1) % 2 = 1 ↔ x % 2 = 0 := by omega
  have hm (x : ℤ) : (x-1) % 2 = 1 ↔ x % 2 = 0 := by omega
  simp only [stalled, update_eq, hp, hm]
  rcases coordinate_cases i with rfl | rfl | rfl | ⟨hi, hi0, hip, him⟩ | ⟨hi, hi0, hip, him⟩ <;>
    rcases coordinate_cases j with rfl | rfl | rfl | ⟨hj, hj0, hjp, hjm⟩ | ⟨hj, hj0, hjp, hjm⟩ <;>
    (try simp_all only []) <;> norm_num

theorem stalled_axis (i : ℤ) : stalled i 0 = decide (i = 0) := by simp [stalled]

theorem stalled_support : stalled 2 1 = false := rfl

theorem stalled_diagonal : stalled 1 1 = true := rfl

/-- The stationary comparison configuration has all square symmetries. -/
theorem stalled_swap (i j : ℤ) : stalled j i = stalled i j := by
  simp [stalled, and_comm]

theorem stalled_neg_i (i j : ℤ) : stalled (-i) j = stalled i j := by
  unfold stalled
  have h : ((-i = 0 ∧ j = 0) ∨ ((-i) % 2 = 1 ∧ j % 2 = 1)) =
      ((i = 0 ∧ j = 0) ∨ (i % 2 = 1 ∧ j % 2 = 1)) := by
    apply propext
    omega
  simp only [h]

theorem stalled_neg_j (i j : ℤ) : stalled i (-j) = stalled i j := by
  rw [← stalled_swap, stalled_neg_i, stalled_swap]

/-- Evolution from an arbitrary initial configuration. -/
def evolve (init : ℤ → ℤ → Bool) : ℕ → ℤ → ℤ → Bool
  | 0 => init
  | t+1 => fun i j => update (evolve init t i j) (evolve init t (i+1) j)
      (evolve init t (i-1) j) (evolve init t i (j+1)) (evolve init t i (j-1))

theorem stalled_evolve (t : ℕ) (i j : ℤ) : evolve stalled t i j = stalled i j := by
  induction t generalizing i j with
  | zero => rfl
  | succ t ih => simp only [evolve, ih, stalled_fixed]

/-- Symmetry, a permanently lit origin and a dark outer axis alone do not imply the clock. -/
theorem stationary_clock_countermodel :
    (∀ t : ℕ, evolve stalled t 0 0 = true) ∧
    (∀ t : ℕ, ∀ i : ℤ, i ≠ 0 → evolve stalled t i 0 = false) ∧
    (∀ t : ℕ, evolve stalled t 2 1 = false) := by
  simp [stalled_evolve, stalled_axis, stalled_support]

def fieldUpdate (f : ℤ → ℤ → Bool) (i j : ℤ) : Bool :=
  update (f i j) (f (i+1) j) (f (i-1) j) (f i (j+1)) (f i (j-1))

def normalize (f : ℤ → ℤ → Bool) (p : ℤ) (i j : ℤ) : Bool :=
  if (p-i-j) % 2 = 0 then fieldUpdate f i j else f i j

theorem normalize_fixed (f : ℤ → ℤ → Bool) (p i j : ℤ)
    (hp : (p-i-j) % 2 = 0) :
    fieldUpdate (normalize f p) i j = normalize f p i j := by
  have he : ¬ (p-(i+1)-j) % 2 = 0 := by omega
  have hw : ¬ (p-(i-1)-j) % 2 = 0 := by omega
  have hn : ¬ (p-i-(j+1)) % 2 = 0 := by omega
  have hs : ¬ (p-i-(j-1)) % 2 = 0 := by omega
  simp only [fieldUpdate, normalize, hp, he, hw, hn, hs, if_pos, ite_false,
    update_idempotent]

theorem paired_of_fixed (f : ℤ → ℤ → Bool) (p : ℤ)
    (hf : ∀ i j : ℤ, (p-i-j) % 2 = 0 → fieldUpdate f i j = f i j)
    (t : ℕ) (i j : ℤ) (hp : (p+(t:ℤ)-i-j) % 2 = 0) :
    evolve f (t+1) i j = evolve f t i j := by
  induction t generalizing i j with
  | zero => exact hf i j (by simpa using hp)
  | succ t ih =>
    have he := ih (i+1) j (by omega)
    have hw := ih (i-1) j (by omega)
    have hn := ih i (j+1) (by omega)
    have hs := ih i (j-1) (by omega)
    change update (evolve f (t+1) i j) (evolve f (t+1) (i+1) j)
      (evolve f (t+1) (i-1) j) (evolve f (t+1) i (j+1))
      (evolve f (t+1) i (j-1)) = evolve f (t+1) i j
    rw [he, hw, hn, hs]
    change update (update _ _ _ _ _) _ _ _ _ = update _ _ _ _ _
    exact update_idempotent _ _ _ _ _

theorem normalize_paired (f : ℤ → ℤ → Bool) (p : ℤ) (t : ℕ) (i j : ℤ)
    (hp : (p+(t:ℤ)-i-j) % 2 = 0) :
    evolve (normalize f p) (t+1) i j = evolve (normalize f p) t i j :=
  paired_of_fixed (normalize f p) p (normalize_fixed f p) t i j hp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a284024.R1.lean (via LTS Wiki)
lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a284024.R1.lean (via LTS Wiki)
lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a284024.R1.lean (via LTS Wiki)
lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a284024.R1.lean (via LTS Wiki)
lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a284024.R1.lean (via LTS Wiki)
lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a284024.R1.lean (via LTS Wiki)
lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]


def rowUpdate (c e w n s : ℕ) : ℕ :=
  e ^^^ w ^^^ n ^^^ s ^^^ (e &&& w &&& n) ^^^ (e &&& w &&& s) ^^^
    (e &&& n &&& s) ^^^ (w &&& n &&& s) ^^^ (e &&& w &&& n &&& s) ^^^
    c ^^^ (c &&& (e ||| w ||| n ||| s))

theorem rowUpdate_bit (c e w n s x : ℕ) :
    (rowUpdate c e w n s).testBit x =
      update (c.testBit x) (e.testBit x) (w.testBit x) (n.testBit x) (s.testBit x) := by
  simp only [rowUpdate, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases c.testBit x <;> cases e.testBit x <;> cases w.testBit x <;>
    cases n.testBit x <;> cases s.testBit x <;> rfl

def reflectedPred (x : ℕ) : ℕ := if x=0 then 1 else x-1

theorem one_bit (x : ℕ) : (1 : ℕ).testBit x = decide (x=0) := by
  cases x with
  | zero => rfl
  | succ x => rw [Nat.testBit_add_one]; simp

def westRow (c : ℕ) : ℕ := (c <<< 1) ||| ((c >>> 1) &&& 1)

theorem westRow_bit (c x : ℕ) : (westRow c).testBit x = c.testBit (reflectedPred x) := by
  simp only [westRow, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, one_bit]
  cases x <;> simp [reflectedPred]


def lineStep (S v : ℕ) : ℕ :=
  rowUpdate v (v >>> 1) (v <<< 1) (v >>> S) (v <<< S)

def lineState (S offset : ℕ) : ℕ → ℕ
  | 0 => 1 <<< offset
  | t+1 => lineStep S (lineState S offset t)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem line_trial : (lineState 65 2112 30).testBit (2112+2+65) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem line_trial_100 : (lineState 205 21012 100).testBit (21012+2+205) = true := by
  decide +kernel

def embedZ (N S : ℕ) (i j : ℤ) : ℤ := (N : ℤ)*((S : ℤ)+1)+i+(S : ℤ)*j

theorem embedZ_nonneg (N S : ℕ) (i j : ℤ)
    (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) : 0 ≤ embedZ N S i j := by
  have hi' : -(N : ℤ) ≤ i := by omega
  have hj' : -(N : ℤ) ≤ j := by omega
  have hp := mul_le_mul_of_nonneg_left hj' (show (0 : ℤ) ≤ S by omega)
  unfold embedZ
  nlinarith

theorem embedZ_interior (N S : ℕ) (i j : ℤ)
    (hi : i.natAbs < N) (hj : j.natAbs < N) : (S : ℤ)+1 ≤ embedZ N S i j := by
  have hi' : -(N : ℤ)+1 ≤ i := by omega
  have hj' : -(N : ℤ)+1 ≤ j := by omega
  have hp := mul_le_mul_of_nonneg_left hj' (show (0 : ℤ) ≤ S by omega)
  unfold embedZ
  nlinarith

theorem embedZ_initial (N S : ℕ) (hS : N < S) (i j : ℤ)
    (hi : i.natAbs ≤ N) : embedZ N S i j = (N : ℤ)*((S : ℤ)+1) ↔ i=0 ∧ j=0 := by
  unfold embedZ
  constructor
  · intro h
    have hilo : -(N : ℤ) ≤ i := by omega
    have hihi : i ≤ (N : ℤ) := by omega
    have hj : j=0 := by
      by_contra hh
      have hcases : j ≤ -1 ∨ 1 ≤ j := by omega
      rcases hcases with hj | hj
      · have hp := mul_le_mul_of_nonneg_left hj (show (0 : ℤ) ≤ S by omega)
        nlinarith
      · have hp := mul_le_mul_of_nonneg_left hj (show (0 : ℤ) ≤ S by omega)
        nlinarith
    constructor <;> simp_all
  · rintro ⟨rfl,rfl⟩
    simp

def embed (N S : ℕ) (i j : ℤ) : ℕ := (embedZ N S i j).toNat

theorem embed_steps (N S : ℕ) (i j : ℤ)
    (hi : i.natAbs < N) (hj : j.natAbs < N) :
    embed N S (i+1) j = embed N S i j + 1 ∧
    embed N S (i-1) j = embed N S i j - 1 ∧
    embed N S i (j+1) = embed N S i j + S ∧
    embed N S i (j-1) = embed N S i j - S ∧
    S ≤ embed N S i j ∧ 1 ≤ embed N S i j := by
  have hz := embedZ_interior N S i j hi hj
  have he : embedZ N S (i+1) j = embedZ N S i j + 1 := by unfold embedZ; ring
  have hw : embedZ N S (i-1) j = embedZ N S i j - 1 := by unfold embedZ; ring
  have hn : embedZ N S i (j+1) = embedZ N S i j + S := by unfold embedZ; ring
  have hs : embedZ N S i (j-1) = embedZ N S i j - S := by unfold embedZ; ring
  unfold embed
  rw [he,hw,hn,hs]
  omega

theorem lineStep_bit (S v k : ℕ) (hS : S ≤ k) (h1 : 1 ≤ k) :
    (lineStep S v).testBit k = update (v.testBit k) (v.testBit (k+1))
      (v.testBit (k-1)) (v.testBit (k+S)) (v.testBit (k-S)) := by
  simp [lineStep, rowUpdate_bit, hS, h1, Nat.add_comm]

theorem line_initial (N S : ℕ) (hS : N < S) (i j : ℤ)
    (hi : i.natAbs ≤ N) (hj : j.natAbs ≤ N) :
    cell 782 0 i j = (lineState S (N*(S+1)) 0).testBit (embed N S i j) := by
  simp only [cell, lineState, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hz := embedZ_nonneg N S i j hi hj
  have he := embedZ_initial N S hS i j hi
  have hoff : ((N*(S+1) : ℕ) : ℤ) = (N : ℤ)*((S : ℤ)+1) := by push_cast; rfl
  unfold embed
  omega

theorem cell_line (N S : ℕ) (hS : N < S) (t : ℕ) (i j : ℤ)
    (hi : t+i.natAbs ≤ N) (hj : t+j.natAbs ≤ N) :
    cell 782 t i j = (lineState S (N*(S+1)) t).testBit (embed N S i j) := by
  induction t generalizing i j with
  | zero => exact line_initial N S hS i j (by omega) (by omega)
  | succ t ih =>
    obtain ⟨he,hw,hn,hs,hS',h1⟩ := embed_steps N S i j (by omega) (by omega)
    rw [cell_step, ih i j (by omega) (by omega),
      ih (i+1) j (by omega) (by omega), ih (i-1) j (by omega) (by omega),
      ih i (j+1) (by omega) (by omega), ih i (j-1) (by omega) (by omega),
      lineState, lineStep_bit S _ _ hS' h1, he,hw,hn,hs]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem line_trial_500 : (lineState 503 253008 500).testBit 253513 = true := by
  decide +kernel

theorem support_at_500 : cell 782 500 2 1 = true := by
  rw [cell_line 502 503 (by omega) 500 2 1 (by norm_num) (by norm_num)]
  exact line_trial_500

def lineA (N S n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n+1),
    if (lineState S (N*(S+1)) n).testBit (N*(S+1)+k-n) then (10 : ℤ)^(n-k) else 0

theorem a_eq_line (N S n : ℕ) (hS : N < S) (hN : 2*n ≤ N) : a n = lineA N S n := by
  unfold a lineA
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  have ha : ((k : ℤ)-n).natAbs = n-k := by omega
  rw [cell_line N S hS n ((k : ℤ)-n) 0 (by omega) (by simp; omega)]
  have hoff : n ≤ N*(S+1) := by nlinarith
  have he : embed N S ((k : ℤ)-n) 0 = N*(S+1)+k-n := by
    unfold embed embedZ
    have hc : ((N*(S+1) : ℕ) : ℤ) = (N : ℤ)*((S : ℤ)+1) := by push_cast; rfl
    simp only [mul_zero, add_zero]
    rw [← hc]
    omega
  rw [he]



theorem east_outside (t : ℕ) (i j : ℤ) (h : (t : ℤ) < i) : cell 782 t i j = false := by
  induction t generalizing i j with
  | zero => simp only [cell, decide_eq_false_iff_not]; omega
  | succ t ih =>
    rw [cell_step, ih i j (by omega), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega)]
    rfl

def FrameEq (T P L : ℕ) : Prop := ∀ d j : ℤ, d+j.natAbs ≤ (L : ℤ) →
    cell 782 (T+P) ((T+P : ℕ)-d) j = cell 782 T ((T : ℤ)-d) j

theorem frame_advance (T P L : ℕ) (h : FrameEq T P L) : FrameEq (T+1) P L := by
  intro d j hd
  rw [show T+1+P=T+P+1 by omega, cell_step, cell_step]
  congr 1
  · convert h (d-1) j (by omega) using 1 <;> congr 1 <;> push_cast <;> ring
  · convert h (d-2) j (by omega) using 1 <;> congr 1 <;> push_cast <;> ring
  · convert h d j hd using 1 <;> congr 1 <;> push_cast <;> ring
  · convert h (d-1) (j+1) (by omega) using 1 <;> congr 1 <;> push_cast <;> ring
  · convert h (d-1) (j-1) (by omega) using 1 <;> congr 1 <;> push_cast <;> ring

theorem frame_forever (T P L : ℕ) (h : FrameEq T P L) (k : ℕ) : FrameEq (T+k) P L := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa [Nat.add_assoc] using frame_advance (T+k) P L ih

theorem cell_abs_j (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t i (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq j with h | h
  · conv_lhs => rw [h]
  · conv_lhs => rw [h]
    exact cell_neg_j _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame64_certificate : ∀ d y : Fin 65, d.val+y.val ≤ 64 →
    (lineState 309 (308*310) 154).testBit (embed 308 309 ((154 : ℤ)-d.val) y.val) =
    (lineState 309 (308*310) 90).testBit (embed 308 309 ((90 : ℤ)-d.val) y.val) := by
  decide +kernel

theorem frame64_initial : FrameEq 90 64 64 := by
  intro d j hd
  by_cases hdn : d < 0
  · rw [east_outside 154 _ _ (by omega), east_outside 90 _ _ (by omega)]
  have hd0 : 0 ≤ d := by omega
  have hy : j.natAbs ≤ 64 := by omega
  have hdc : (d.toNat : ℤ) = d := by omega
  rw [cell_abs_j (90+64), cell_abs_j 90]
  rw [cell_line 308 309 (by omega) 154 _ _ (by omega) (by omega),
      cell_line 308 309 (by omega) 90 _ _ (by omega) (by omega)]
  have hc := frame64_certificate ⟨d.toNat,by omega⟩ ⟨j.natAbs,by omega⟩ (by dsimp; omega)
  convert hc using 1 <;> congr 1 <;> norm_num [hdc]

theorem frame64_periodic (t : ℕ) (ht : 90 ≤ t) (d j : ℤ)
    (hd : d+j.natAbs ≤ 64) :
    cell 782 (t+64) ((t+64 : ℕ)-d) j = cell 782 t ((t : ℤ)-d) j := by
  obtain ⟨k,rfl⟩ : ∃ k, t=90+k := ⟨t-90,by omega⟩
  exact frame_forever 90 64 64 frame64_initial k d j hd

theorem sheared_translation64 (k x y : ℕ) (hdepth : 2*k+2*y ≤ 64)
    (ht : 90 ≤ 2*k+x+y) :
    cell 782 (2*k+x+y+64) (x+64 : ℕ) y = cell 782 (2*k+x+y) x y := by
  have h := frame64_periodic (2*k+x+y) ht (2*k+y) y (by simp only [Int.natAbs_natCast]; push_cast; omega)
  convert h using 1 <;> congr 1 <;> push_cast <;> ring


theorem bool_map_cube (f : Bool → Bool) (b : Bool) : f (f (f b)) = f b := by
  cases h0 : f false <;> cases h1 : f true <;> cases b <;> simp [h0,h1]

def drive (f : ℕ → Bool → Bool) (t : ℕ) : ℕ → Bool → Bool
  | 0 => id
  | n+1 => fun b => f (t+n) (drive f t n b)

theorem drive_add (f : ℕ → Bool → Bool) (t m n : ℕ) (b : Bool) :
    drive f t (m+n) b = drive f (t+m) n (drive f t m b) := by
  induction n with
  | zero => simp [drive]
  | succ n ih =>
    change f (t+(m+n)) (drive f t (m+n) b) = f ((t+m)+n) (drive f (t+m) n (drive f t m b))
    rw [ih]
    congr 1
    omega

theorem drive_periodic (f : ℕ → Bool → Bool) (T P : ℕ)
    (hf : ∀ t, T ≤ t → f (t+P) = f t) (t n : ℕ) (ht : T ≤ t) (b : Bool) :
    drive f (t+P) n b = drive f t n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [drive,ih]
    rw [show t+P+n=(t+n)+P by omega, hf (t+n) (by omega)]

theorem drive_sequence (f : ℕ → Bool → Bool) (x : ℕ → Bool)
    (hx : ∀ t, x (t+1) = f t (x t)) (t n : ℕ) : drive f t n (x t) = x (t+n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [drive,ih,Nat.add_succ,hx]

theorem driven_eventual_period (f : ℕ → Bool → Bool) (x : ℕ → Bool)
    (hx : ∀ t, x (t+1) = f t (x t)) (T P : ℕ)
    (hf : ∀ t, T ≤ t → f (t+P) = f t) (n : ℕ) (hn : T+P ≤ n) :
    x (n+2*P) = x n := by
  let t := n-P
  have ht : T ≤ t := by dsimp [t]; omega
  have hnt : n=t+P := by dsimp [t]; omega
  let g := drive f t P
  have h1 (b : Bool) : drive f (t+P) P b = g b := drive_periodic f T P hf t P ht b
  have h2 (b : Bool) : drive f (t+P+P) P b = g b := by
    rw [drive_periodic f T P hf (t+P) P (by omega), h1]
  have h3 : drive f t (P+P+P) (x t) = g (g (g (x t))) := by
    rw [drive_add f t (P+P) P, drive_add f t P P]
    rw [show t+(P+P)=t+P+P by omega, h2,h1]
  calc
    x (n+2*P) = x (t+(P+P+P)) := by congr 1; omega
    _ = drive f t (P+P+P) (x t) := (drive_sequence f x hx t _).symm
    _ = g (g (g (x t))) := h3
    _ = g (x t) := bool_map_cube g (x t)
    _ = x (t+P) := drive_sequence f x hx t P
    _ = x n := by rw [← hnt]

def front (t : ℕ) (d j : ℤ) : Bool := cell 782 t ((t : ℤ)-d) j

theorem front_step (t : ℕ) (d j : ℤ) :
    front (t+1) d j = update (front t (d-1) j) (front t (d-2) j)
      (front t d j) (front t (d-1) (j+1)) (front t (d-1) (j-1)) := by
  unfold front
  rw [cell_step]
  congr 1 <;> congr 1 <;> push_cast <;> ring

theorem front_negative (t : ℕ) (d j : ℤ) (hd : d < 0) : front t d j = false :=
  east_outside t _ j (by omega)

theorem front_zero_step (t : ℕ) (j : ℤ) : front (t+1) 0 j = front t 0 j := by
  rw [front_step]
  simp only [zero_sub]
  rw [front_negative t (-1) j (by omega), front_negative t (-2) j (by omega),
    front_negative t (-1) (j+1) (by omega), front_negative t (-1) (j-1) (by omega)]
  cases front t 0 j <;> rfl

theorem front_dyadic_period (d t : ℕ) (ht : 2^d-1 ≤ t) (r j : ℤ) (hr : r ≤ (d : ℤ)) :
    front (t+2^d) r j = front t r j := by
  induction d generalizing t r j with
  | zero =>
    have hr0 : r ≤ 0 := by simpa using hr
    by_cases he : r=0
    · subst r
      simpa using front_zero_step t j
    · rw [front_negative _ _ _ (by omega), front_negative _ _ _ (by omega)]
  | succ d ih =>
    have hp : 0 < (2 : ℕ)^d := by positivity
    have hpow : (2 : ℕ)^(d+1) = 2^d+2^d := by rw [pow_succ]; omega
    rw [hpow] at ht ⊢
    by_cases hr0 : r ≤ (d : ℤ)
    · calc
        front (t+(2^d+2^d)) r j = front ((t+2^d)+2^d) r j := by congr 1; omega
        _ = front (t+2^d) r j := ih (t+2^d) (by omega) r j hr0
        _ = front t r j := ih t (by omega) r j hr0
    · have hr1 : r=(d : ℤ)+1 := by omega
      subst r
      let f : ℕ → Bool → Bool := fun n b =>
        update (front n d j) (front n ((d : ℤ)-1) j) b
          (front n d (j+1)) (front n d (j-1))
      have hx (n : ℕ) : front (n+1) ((d : ℤ)+1) j = f n (front n ((d : ℤ)+1) j) := by
        dsimp only [f]
        convert front_step n ((d : ℤ)+1) j using 1 <;> congr 1 <;> congr 1 <;> ring
      have hf (n : ℕ) (hn : 2^d-1 ≤ n) : f (n+2^d) = f n := by
        funext b
        dsimp only [f]
        rw [ih n hn d j (by omega), ih n hn ((d : ℤ)-1) j (by omega),
          ih n hn d (j+1) (by omega), ih n hn d (j-1) (by omega)]
      have hh := driven_eventual_period f (fun n => front n ((d : ℤ)+1) j) hx
        (2^d-1) (2^d) hf t (by omega)
      simpa only [two_mul] using hh

#print axioms front_dyadic_period
end A284024Work
