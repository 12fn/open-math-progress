import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Perm.Cycle.Basic

/- The cutting rule for arbitrary lags, arbitrary successor permutations
   (including disconnected ones), and arbitrary alphabets. -/

open Equiv
namespace Cuts
variable {X Z A : Type*}

def lag (p : Perm X) (s : X → A) (d : ℕ) (x : X) := (s x, s ((p ^ d) x))

-- Cut z is immediately after position c z. The new successor is q.
structure Rewire (p q : Perm X) (c : Z → X) (P : Perm Z) (k : ℕ) : Prop where
  inj : Function.Injective c
  gap : ∀ (z w : Z) (m : ℕ), 0 < m → m < k → (p ^ m) (c z) ≠ c w
  onCut : ∀ z, q (c z) = p (c (P z))
  offCut : ∀ x, x ∉ Set.range c → q x = p x

variable {p q : Perm X} {c : Z → X} {P : Perm Z} {k d : ℕ}

theorem avoid (h : Rewire p q c P k) (x : X) (n : ℕ)
    (away : ∀ i : ℕ, i < n → (p ^ i) x ∉ Set.range c) :
    (q ^ n) x = (p ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' p, Perm.mul_apply, Perm.mul_apply,
      ih (fun i hi => away i (by omega)), h.offCut _ (away n (by omega))]

def start (p : Perm X) (c : Z → X) (i : ℕ) (z : Z) := (p ^ i)⁻¹ (c z)

theorem starts_disjoint (h : Rewire p q c P k) {i j : ℕ} (z w : Z)
    (hij : i < j) (hj : j < k) : start p c i z ≠ start p c j w := by
  intro heq
  have hw : (p ^ j) (start p c i z) = c w := by rw [heq]; simp [start]
  apply h.gap z w (j-i) (by omega) (by omega)
  rw [show j = (j-i)+i by omega, pow_add, Perm.mul_apply] at hw
  simpa [start] using hw

def slots (h : Rewire p q c P k) (hd : d ≤ k) : Fin d × Z ↪ X where
  toFun r := start p c r.1.val r.2
  inj' := by
    rintro ⟨i,z⟩ ⟨j,w⟩ heq
    change start p c i.val z = start p c j.val w at heq
    rcases lt_trichotomy i.val j.val with hij|hij|hij
    · exact (starts_disjoint h z w hij (by omega) heq).elim
    · have : i = j := Fin.ext hij
      subst j
      have : z = w := h.inj ((p^i.val)⁻¹.injective heq)
      subst w
      rfl
    · exact (starts_disjoint h w z hij (by omega) heq.symm).elim

theorem across (h : Rewire p q c P k) (hd : d ≤ k) {i : ℕ} (hi : i < d)
    (z : Z) : (q ^ d) (start p c i z) = (p ^ (d-i)) (c (P z)) := by
  have pre : (q ^ i) (start p c i z) = c z := by
    rw [avoid h]
    · simp [start]
    · rintro j hj ⟨w,hw⟩
      exact starts_disjoint h w z hj (by omega) (Perm.inv_eq_iff_eq.mpr hw)
  have post : (q ^ (d-i-1)) (p (c (P z))) = (p ^ (d-i-1)) (p (c (P z))) := by
    apply avoid h
    rintro j hj ⟨w,hw⟩
    apply h.gap (P z) w (j+1) (by omega) (by omega)
    rw [pow_succ, Perm.mul_apply, ← hw]
  calc
    _ = (q ^ (d-i-1)) (q ((q ^ i) (start p c i z))) := by
      rw [← Perm.mul_apply, ← Perm.mul_apply, mul_assoc, ← pow_succ', ← pow_add,
        show d-i-1+(i+1) = d by omega]
    _ = _ := by
      rw [pre, h.onCut, post, ← Perm.mul_apply, ← pow_succ,
        show d-i-1+1 = d-i by omega]

def byRow (R : Fin d → Perm Z) : Perm (Fin d × Z) where
  toFun r := (r.1, R r.1 r.2)
  invFun r := (r.1, (R r.1)⁻¹ r.2)
  left_inv := by rintro ⟨i,z⟩; simp
  right_inv := by rintro ⟨i,z⟩; simp

-- For each crossing offset i the hypothesis gives exactly the reindexing of
-- the crossing list. The conclusion reindexes ALL pairs at this lag.
theorem preserve (h : Rewire p q c P k) (hd : d ≤ k) (s : X → A)
    (R : Fin d → Perm Z)
    (cross : ∀ (i : Fin d) (z : Z),
      (s (start p c i.val z), s ((p ^ (d-i.val)) (c (P z)))) =
      (s (start p c i.val (R i z)), s ((p ^ (d-i.val)) (c (R i z))))) :
    ∃ e : Perm X, ∀ x, lag q s d x = lag p s d (e x) := by
  refine ⟨(byRow R).viaEmbedding (slots h hd), ?_⟩
  intro x
  by_cases hx : x ∈ Set.range (slots h hd)
  · obtain ⟨⟨i,z⟩,rfl⟩ := hx
    rw [Perm.viaEmbedding_apply]
    change lag q s d (start p c i.val z) = lag p s d (start p c i.val (R i z))
    have orig : (p ^ d) (start p c i.val (R i z)) = (p ^ (d-i.val)) (c (R i z)) := by
      rw [← show (p ^ (d-i.val)) * (p ^ i.val) = p ^ d by
        rw [← pow_add, Nat.sub_add_cancel i.isLt.le]]
      simp [start]
    unfold lag
    rw [across h hd i.isLt, orig, cross]
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ x hx]
    unfold lag
    rw [avoid h]
    rintro i hi ⟨z,hz⟩
    exact hx ⟨(⟨i,hi⟩,z),Perm.inv_eq_iff_eq.mpr hz⟩

#print axioms preserve
end Cuts
