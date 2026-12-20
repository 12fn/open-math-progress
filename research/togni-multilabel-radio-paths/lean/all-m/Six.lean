import Packing
import TableSix

namespace Six
open Finset Strip

/-- A bit in layer d of the profile blocks a row d columns from now.
Only bits at actual future points must be clear. -/
def Clear (C : ℤ → Finset ℕ) (i offset bits : ℕ) : Prop :=
  ∀ d : ℕ, ∀ y ∈ C (↑(i+d : ℕ)), y < 19 →
    bits.testBit (offset + 19*d + y) = false

theorem banClear {C : ℤ → Finset ℕ} (v : Separated 6 C)
    {i y : ℕ} (hy : y ∈ C i) (lt : y < 19) : Clear C (i+1) 0 (ban y) := by
  intro d z hz lz
  have sep := v i (↑(i+1+d : ℕ)) y hy z hz (by left; omega)
  by_cases h : d < 6
  · have finite : ∀ a b : Fin 19, ∀ j : Fin 6,
        7 ≤ j.val+1+(a.val-b.val)+(b.val-a.val) →
        (ban a.val).testBit (0 + 19*j.val + b.val) = false := by decide +kernel
    exact finite ⟨y,lt⟩ ⟨z,lz⟩ ⟨d,h⟩ (by dsimp; omega)
  unfold ban
  rw [Nat.testBit_mod_two_pow]
  simp [show ¬19*d + z < 114 by omega]

def Next (C : ℤ → Finset ℕ) (i s cost : ℕ) : Prop :=
  ∃ j < 6386, s%512 + 8*cost ≤ 131 + (table j)%512 ∧ Clear C (i+1) 9 (table j)

theorem edgeSound {C : ℤ → Finset ℕ} {i s links c cost added : ℕ}
    (hs : Clear C i 9 s) (ha : Clear C (i+1) 0 added)
    (h : edge s links c cost added) : Next C i s cost := by
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨_,h.1.1,h.1.2,?_⟩
  intro d y hy lt
  have a := hs (1+d) y (by rwa [← Nat.add_assoc]) lt
  have b := ha d y hy lt
  have e := congrArg (fun x : ℕ => x.testBit (0+19*d+y)) h.2
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight] at e
  rw [show 28 + (0+19*d+y) = 9+19*(1+d)+y by omega, a, b,
    show 9 + (0+19*d+y) = 9+19*d+y by omega] at e
  simpa using e.symm

/-- The recursion may stop at any point. Otherwise it can take the largest
remaining row and continue at least seven rows below it. -/
theorem scanSound {C : ℤ → Finset ℕ} (v : Separated 6 C) {i s links : ℕ}
    (hs : Clear C i 9 s) (k n c cost added : ℕ) (A : Finset ℕ)
    (ha : Clear C (i+1) 0 added) (hn : n ≤ 7*k) (size : n ≤ 19)
    (mem : ∀ y ∈ A, y ∈ C i ∧ y < n)
    (h : scan s links k n c cost added) : Next C i s (cost + A.sum wt) := by
  induction k generalizing n c cost added A with
  | zero =>
    have empty : A = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro y hy
      have := mem y hy
      omega)
    rw [empty, sum_empty, Nat.add_zero]
    exact edgeSound hs ha h
  | succ k ih =>
    rw [scan, Bool.and_eq_true, List.all_eq_true] at h
    rcases A.eq_empty_or_nonempty with e|ne
    · rw [e, sum_empty, Nat.add_zero]
      exact edgeSound hs ha h.1
    let y := A.max' ne
    have hy : y ∈ A := max'_mem _ _
    obtain ⟨cy,ny⟩ := mem y hy
    have bit := hs 0 y cy (by omega)
    have recStep := h.2 y (List.mem_range.mpr ny)
    simp only [Nat.mul_zero, Nat.add_zero] at bit
    rw [bit, Bool.false_or] at recStep
    rw [← add_sum_erase _ wt hy, ← Nat.add_assoc]
    apply ih (y-6) (c+2^y) (cost+wt y) (added ||| ban y) (A.erase y) _ (by omega)
      (by omega) _ recStep
    · intro d z hz lz
      rw [Nat.testBit_or, ha d z hz lz, banClear v cy (by omega) d z hz lz]
      rfl
    · intro z hz
      obtain ⟨ne',hz'⟩ := mem_erase.mp hz
      have le : z ≤ y := le_max' _ _ hz'
      have cz := (mem z hz').1
      have sep := v i i z cz y cy (.inr ne')
      exact ⟨cz,by omega⟩

def weight (y : ℕ) := if y < 19 then wt y else 0

theorem boundary (C : ℤ → Finset ℕ) (v : Separated 6 C) (n : ℕ) :
    8 * (∑ i ∈ range n, (C i).sum weight) ≤ 131*n + 511 := by
  have walk (t : ℕ) : ∃ j < 6386, Clear C t 9 (table j) ∧
      8 * (∑ i ∈ range t, (C i).sum weight) ≤ 131*t + (table j)%512 := by
    induction t with
    | zero =>
      refine ⟨0,by decide,?_,by simp⟩
      simp [Clear,start]
    | succ t ih =>
      obtain ⟨j,hj,clear,le⟩ := ih
      obtain ⟨links,h⟩ := checked j (by omega) hj
      obtain ⟨l,hl,ineq,next⟩ := scanSound v clear 3 19 0 0 0 ((C t).filter (· < 19))
        (by simp [Clear]) (by decide) (by decide) (fun _ hy => mem_filter.mp hy)
        (links := links) h
      refine ⟨l,hl,next,?_⟩
      rw [sum_range_succ]
      rw [sum_filter] at ineq
      unfold weight at le ⊢
      omega
  obtain ⟨j,_,_,le⟩ := walk n
  omega

def ball6 : Finset Cell :=
  {(-3,0), (-2,-1), (-2,0), (-2,1), (-1,-2), (-1,-1), (-1,0), (-1,1), (-1,2),
   (0,-3), (0,-2), (0,-1), (0,0), (0,1), (0,2), (0,3),
   (1,-2), (1,-1), (1,0), (1,1), (1,2), (2,-1), (2,0), (2,1), (3,0)}

theorem radius6 : ∀ d ∈ ball6, d.1.natAbs + d.2.natAbs ≤ 3 := by
  simp only [ball6, mem_insert, mem_singleton]
  rintro d (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem edgeCount6 (y : ℕ) :
    (ball6.filter fun d => (y : ℤ) + d.2 < 16).card = weight y ∧
    (ball6.filter fun d => (y : ℤ) - d.2 < 16).card = weight y := by
  by_cases h : y < 19
  · have small : ∀ i : Fin 19,
        (ball6.filter fun d => (i.val : ℤ) + d.2 < 16).card = weight i.val ∧
        (ball6.filter fun d => (i.val : ℤ) - d.2 < 16).card = weight i.val := by decide +kernel
    exact small ⟨y,h⟩
  rw [weight, if_neg h, card_eq_zero, card_eq_zero]
  constructor <;> apply filter_eq_empty_iff.mpr <;> intro d hd <;> have := radius6 d hd <;> omega

theorem packing6 {C : ℤ → Finset ℕ} {m n : ℕ} (hm : 2 ≤ m)
    (v : Separated 6 C) (ht : ∀ i, ∀ x ∈ C i, x ≤ 25*m-2)
    (count : ∀ i : ℕ, i < n → (C i).card = m) :
    n ≤ 600*m + 2267 := by
  have vol := volume ball6 3 16 weight radius6 edgeCount6
    (q := 8) (L := 131*n+511) (fun A h => boundary A h n) (by omega) v ht count
  rw [show ball6.card = 25 by decide] at vol
  have id : (n+2*3)*(25*m-2+1-2*16) + (n+2*3)*33 = (n+2*3)*(25*m) := by
    rw [← Nat.left_distrib, show 25*m-2+1-2*16+33 = 25*m by omega]
  linarith only [vol, id]

end Six
