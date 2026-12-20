import Mofs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace Parity
abbrev F := ZMod 2
abbrev Mat (n : ℕ) := Fin (n+2) → Fin (n+2) → F
variable {n k : ℕ}

def lines (X : Mat n) (b : F) :=
  (∀ i, ∑ j, X i j = b) ∧ (∀ j, ∑ i, X i j = b)
def dp (X Y : Mat n) : F := ∑ i, ∑ j, X i j * Y i j
def norm (Y : Mat n) : Mat n := fun i j => Y i j - Y 0 j - Y i 0 + Y 0 0

theorem normLines (Y : Mat n) (h : lines Y 0) (hn : (↑(n+2 : ℕ) : F) = 0) :
    lines (norm Y) 0 := by
  constructor <;> intro i <;>
    simp [norm, Finset.sum_add_distrib, Finset.sum_sub_distrib, h.1, h.2,
          nsmul_eq_mul, hn]

theorem normDp (X Y : Mat n) (hx : lines X 1) (hy : lines Y 0)
    (hn : (↑(n+2 : ℕ) : F) = 0) : dp X (norm Y) = dp X Y := by
  have hc : (∑ i, ∑ j, X i j * Y 0 j) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hx.2, one_mul, hy.1]
  unfold dp norm
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hc]
  simp only [← Finset.sum_mul, hx.1, one_mul, hy.2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn, zero_mul, sub_zero, add_zero]

theorem lineZero (v : Fin (n+2) → F) (z : v 0 = 0) (h : ∑ i, v i = 0)
    (h' : ∀ i : Fin n, v i.succ.succ = 0) : ∀ i, v i = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  simp only [z,h',Finset.sum_const_zero, add_zero, zero_add] at h
  intro i
  refine Fin.cases z (fun j => ?_) i
  exact Fin.cases h h' j

def cut (Y : Mat n) : Fin n × Fin n → F :=
  fun t => norm Y t.1.succ.succ t.2.succ.succ

theorem determine (U V : Mat n) (hu : lines U 0) (hv : lines V 0)
    (hn : (↑(n+2 : ℕ) : F) = 0) (h : cut U = cut V) : norm U = norm V := by
  let W : Mat n := fun i j => norm U i j - norm V i j
  have hU := normLines U hu hn
  have hV := normLines V hv hn
  have hw : lines W 0 := by
    constructor <;> intro i <;>
      simp only [W, Finset.sum_sub_distrib,hU.1,hU.2,hV.1,hV.2, sub_self]
  have zr (i) : W i 0 = 0 := by unfold W norm; ring
  have zc (j) : W 0 j = 0 := by unfold W norm; ring
  have rest (i : Fin n) := lineZero (W i.succ.succ) (zr _) (hw.1 _) (fun j =>
    sub_eq_zero.mpr (congrFun h (i,j)))
  funext i j
  exact sub_eq_zero.mp (lineZero (fun t => W t j) (zc j) (hw.2 j) (fun t => rest t j) i)

-- Index zero is the reference square. Only the parities matter here.
theorem upper (A : Fin (k+1) → Mat n) (hn : (↑(n+2 : ℕ) : F) = 0)
    (ha : ∀ i, lines (A i) 1)
    (hp : ∀ i j, dp (A i) (A j) = if i = j then 0 else 1) : k+1 ≤ n*n+1 := by
  let mix := fun (c : Fin k → F) (r s : Fin (n+2)) =>
    ∑ i, c i * (A 0 r s - A i.succ r s)
  have hz (c : Fin k → F) : lines (mix c) 0 := by
    constructor <;> intro i <;> unfold mix <;> rw [Finset.sum_comm] <;>
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib,(ha _).1,(ha _).2, sub_self,
        mul_zero, Finset.sum_const_zero]
  have recover (c : Fin k → F) (j : Fin k) : dp (A j.succ) (norm (mix c)) = c j := by
    rw [normDp _ _ (ha _) (hz _) hn]
    have eq : dp (A j.succ) (mix c) =
        ∑ i, c i * (dp (A j.succ) (A 0) - dp (A j.succ) (A i.succ)) := by
      unfold dp mix
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i r => ∑ t, c i *
        (A j.succ r t * A 0 r t - A j.succ r t * A i.succ r t))]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [eq, Finset.sum_eq_single j]
    · simp [hp]
    · intro i _ ne
      simp [hp, Ne.symm ne]
    · simp
  let encode := fun c => cut (mix c)
  have inj : Function.Injective encode := by
    intro c d h
    have e := determine _ _ (hz c) (hz d) hn h
    funext j
    exact (recover c j).symm.trans ((congrArg (dp (A j.succ)) e).trans (recover d j))
  have le := Fintype.card_le_of_injective encode inj
  simp [ZMod.card] at le
  exact Nat.add_le_add_right ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le) 1
#print axioms upper

open MOFS

theorem sumTen (f : Ix → ℕ) : (∑ i, f i) = sum10 f := by
  simp [sum10, Fin.sum_univ_succ, add_assoc]

theorem bothTen (f : Fin (8+2) → Fin (8+2) → ℕ) :
    (∑ i, ∑ j, f i j) = sum10 (fun i => sum10 (f i)) := by
  rw [← sumTen]
  exact Finset.sum_congr rfl fun i _ => sumTen (f i)

theorem upperTen {m : ℕ} (f : Fin m → Square) (h : Family f) : m ≤ 65 := by
  cases m with
  | zero => decide
  | succ k =>
    let A : Fin (k+1) → Mat 8 := fun a i j => (f a i j).toNat
    apply upper A (by decide)
    · intro a
      constructor <;> intro i
      · unfold A
        rw [← Nat.cast_sum, sumTen, ((h.1 a) i).1]
        decide
      · unfold A
        rw [← Nat.cast_sum, sumTen, ((h.1 a) i).2]
        decide
    · intro a c
      by_cases e : a = c
      · subst c
        have aux (u : Bool) : (u.toNat : F)*u.toNat = u.toNat := by cases u <;> decide
        rw [if_pos rfl]
        simp only [dp, A, aux, ← Nat.cast_sum]
        rw [bothTen]
        have hl : (fun i => sum10 (fun j => (f a i j).toNat)) = fun _ => 5 :=
          funext (fun i => (h.1 a i).1)
        rw [hl]
        decide
      · have aux (u v : Bool) : (u.toNat : F)*v.toNat =
            (((u == true) && (v == true)).toNat : F) := by cases u <;> cases v <;> decide
        rw [if_neg e]
        simp only [dp, A, aux, ← Nat.cast_sum]
        rw [bothTen]
        change (occurrences (f a) (f c) true true : F) = 1
        rw [(h.2 a c e).2.2.2]
        decide
#print axioms upperTen
end Parity
