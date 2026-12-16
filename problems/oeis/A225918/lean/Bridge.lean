import Mathlib
namespace OMA.S_oeis_a225918

def mass (h x y : ℕ) : ℚ := harmonic (y+h) - harmonic (x+h)

noncomputable def blocks (h : ℕ) : ℕ → ℕ × ℚ
  | 0 => (1, 1)
  | n+1 =>
    let (x, t) := blocks h n
    let y := sInf {k : ℕ | t < mass h x k}
    (y, mass h x y)

noncomputable def a (h n : ℕ) : ℤ := (blocks h n).1

/-- The coefficients are constant and indexed from the oldest term. -/
def linearlyRecurrent (h : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ c : Fin d → ℚ, ∀ n : ℕ,
    (a h (n+d) : ℚ) = ∑ i : Fin d, c i * (a h (n+i.val) : ℚ)


end OMA.S_oeis_a225918
namespace OMA.S_oeis_a225921

/-- Step of the pair (a(n-1), a(n)) to (a(n), a(n+1)). -/
noncomputable def step (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, sInf {k : ℕ | (∑ i ∈ Finset.Ioc p.1 p.2, (1 : ℚ) / ((i : ℚ) + 6)) <
      ∑ i ∈ Finset.Ioc p.2 k, (1 : ℚ) / ((i : ℚ) + 6)})

/-- Pairs (a(n+1), a(n+2)) starting from (1, 14). -/
noncomputable def pairSeq : ℕ → ℕ × ℕ
  | 0 => (1, 14)
  | n + 1 => step (pairSeq n)

/-- The sequence A225921 with offset 1 (the value at 0 is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (pairSeq (n - 1)).1

def RecurrenceStatement : Prop := ∃ d : ℕ, ∃ c : Fin d → ℚ, ∃ N : ℕ, ∀ n ≥ N,
    (a (n + d) : ℚ) = ∑ i : Fin d, c i * (a (n + i) : ℚ)

end OMA.S_oeis_a225921

namespace HarmonicShift

open OMA.S_oeis_a225918

private theorem harmonic_mono : Monotone harmonic :=
  monotone_nat_of_le_succ fun n => by
    rw [harmonic_succ]
    exact le_add_of_nonneg_right (by positivity)

private theorem mass_exists (x : ℕ) (v : ℚ) : ∃ k, v < mass 6 x k := by
  let z : ℝ := (v : ℝ) + (harmonic (x + 6) : ℝ) + 1
  let k := ⌊Real.exp z⌋₊
  have hz := log_le_harmonic_floor (Real.exp z) (Real.exp_pos z).le
  rw [Real.log_exp] at hz
  have hk : (harmonic k : ℝ) ≤ harmonic (k+6) := by
    exact_mod_cast harmonic_mono (show k ≤ k+6 by omega)
  refine ⟨k, ?_⟩
  unfold mass
  have hreal : (v : ℝ) < (harmonic (k+6) : ℝ) - (harmonic (x+6) : ℝ) := by
    change z ≤ (harmonic k : ℝ) at hz
    dsimp only [z] at hz
    linarith
  exact_mod_cast hreal

private noncomputable def next (x : ℕ) (v : ℚ) : ℕ := sInf {k | v < mass 6 x k}

private theorem next_spec (x : ℕ) (v : ℚ) : v < mass 6 x (next x v) :=
  Nat.sInf_mem (mass_exists x v)

private theorem blocks_step (n : ℕ) :
    blocks 6 (n+1) =
    (next (blocks 6 n).1 (blocks 6 n).2,
      mass 6 (blocks 6 n).1 (next (blocks 6 n).1 (blocks 6 n).2)) := by
  cases h : blocks 6 n with
  | mk x v => simp [blocks, h, next]

private theorem positive (n : ℕ) : 0 < (blocks 6 n).2 := by
  induction n with
  | zero => decide
  | succ n ih => rw [blocks_step]; exact ih.trans (next_spec _ _)

private theorem increase (n : ℕ) : (blocks 6 n).1 ≤ (blocks 6 (n+1)).1 := by
  by_contra! h
  have hm := harmonic_mono (Nat.add_le_add_right h.le 6)
  have hpos := positive (n+1)
  rw [blocks_step] at hpos hm
  dsimp [mass] at hpos hm
  linarith

private def weight (x y : ℕ) : ℚ := ∑ i ∈ Finset.Ioc x y, (1 : ℚ) / ((i : ℚ)+6)

private theorem telescope (x y : ℕ) (h : x ≤ y) : mass 6 x y = weight x y := by
  induction y, h using Nat.le_induction with
  | base => simp [mass, weight]
  | succ y h ih =>
    have hset : Finset.Ioc x (y+1) = insert (y+1) (Finset.Ioc x y) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    have hy : y+1 ∉ Finset.Ioc x y := by simp
    rw [weight, hset, Finset.sum_insert hy, ←weight, ←ih]
    unfold mass
    rw [show y+1+6 = (y+6)+1 by omega, harmonic_succ]
    push_cast
    ring_nf

private theorem above (x y : ℕ) (v : ℚ) (hv : 0 ≤ v) :
    (v < mass 6 x y) ↔ (v < weight x y) := by
  by_cases h : x ≤ y
  · rw [telescope x y h]
  · have hm := harmonic_mono (Nat.add_le_add_right (Nat.le_of_not_ge h) 6)
    have he : Finset.Ioc x y = ∅ := by
      ext i
      simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      omega
    rw [weight, he, Finset.sum_empty, mass]
    exact iff_of_false (by linarith) (not_lt_of_ge hv)

private theorem initial : next 1 1 = 14 := by
  have h14 : (1 : ℚ) < mass 6 1 14 := by decide +kernel
  have h13 : mass 6 1 13 ≤ 1 := by decide +kernel
  apply Nat.le_antisymm (Nat.sInf_le h14)
  apply le_csInf (show {k | (1 : ℚ) < mass 6 1 k}.Nonempty from ⟨14,h14⟩)
  intro k hk
  by_contra! h
  have hm := harmonic_mono (show k+6 ≤ 13+6 by omega)
  change (1 : ℚ) < harmonic (k+6)-harmonic (1+6) at hk
  unfold mass at h13
  linarith

theorem pairs (n : ℕ) : OMA.S_oeis_a225921.pairSeq n =
    ((blocks 6 n).1, (blocks 6 (n+1)).1) := by
  induction n with
  | zero =>
    change (1,14) = (1,next 1 1)
    rw [initial]
  | succ n ih =>
    rw [OMA.S_oeis_a225921.pairSeq, ih, OMA.S_oeis_a225921.step]
    apply Prod.ext
    · rfl
    · have ht : (blocks 6 (n+1)).2 = mass 6 (blocks 6 n).1 (blocks 6 (n+1)).1 := by
        rw [blocks_step]
      change sInf {k | weight (blocks 6 n).1 (blocks 6 (n+1)).1 <
          weight (blocks 6 (n+1)).1 k} = _
      rw [←telescope _ _ (increase n), ←ht, blocks_step (n+1)]
      change sInf _ = sInf _
      congr 1
      ext k
      exact (above _ _ _ (positive (n+1)).le).symm

theorem endpoints (n : ℕ) :
    OMA.S_oeis_a225921.a (n+1) = (blocks 6 n).1 := by
  simp [OMA.S_oeis_a225921.a, pairs]

theorem recurrence (h : linearlyRecurrent 6) :
    OMA.S_oeis_a225921.RecurrenceStatement := by
  obtain ⟨d, _, c, hc⟩ := h
  refine ⟨d,c,1,?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simpa only [Nat.succ_add, endpoints, a, Int.cast_natCast] using hc j

end HarmonicShift


#print axioms HarmonicShift.recurrence
