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

end A284024Work
