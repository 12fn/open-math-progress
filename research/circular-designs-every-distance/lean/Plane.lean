import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Equiv
namespace Plane

section Translation
variable {V F A : Type*} [AddCommGroup V] [AddCommGroup F]

-- Coordinates inside x+W. We allow arbitrary relabellings on the two sides.
def shift (W : AddSubgroup V) (a : W) : Perm W where
  toFun z := z + a
  invFun z := z - a
  left_inv z := add_sub_cancel_right z a
  right_inv z := sub_add_cancel z a

def coset (x : V) (W : AddSubgroup V) : W ↪ V where
  toFun z := x + z.val
  inj' := by
    intro a b h
    exact Subtype.ext (add_left_cancel h)

noncomputable def route (x : V) (W : AddSubgroup V) (a : W) : Perm V :=
  (shift W a).viaEmbedding (coset x W)

-- m represents M(f,g)a. The formula is local to the coset,
-- so the functions L and R may be arbitrary at every other state.
theorem reindex (x : V) (W : AddSubgroup V) (a m : W) (f g : V →+ F)
    (left : f m.val = 0) (right : g m.val = g a.val)
    (L R : V → A) (l r : F → A)
    (hl : ∀ z : W, L (x + z.val) = l (f (x + z.val)))
    (hr : ∀ z : W, R (x + z.val) = r (g (x + z.val))) :
    ∀ y, (L y, R (route x W a y)) =
       (L (route x W m y), R (route x W m y)) := by
  intro y
  by_cases hy : y ∈ Set.range (coset x W)
  · obtain ⟨z,rfl⟩ := hy
    unfold route
    rw [Perm.viaEmbedding_apply, Perm.viaEmbedding_apply]
    change (L (x + z.val), R (x + (z+a).val)) =
      (L (x + (z+m).val), R (x + (z+m).val))
    rw [hl,hr,hl,hr]
    simp [left, right]
  · unfold route
    rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hy,
        Perm.viaEmbedding_apply_of_notMem _ _ _ hy]

end Translation

section Field
variable {F : Type*} [Field F]

def H (s : F) (z : F × F) := z.1 + s * z.2
def M (s t : F) (d : F × F) : F × F :=
  let h := H t d / (t-s)
  (-s * h,h)

theorem projection {s t : F} (hne : s ≠ t) (d : F × F) :
    H s (M s t d) = 0 ∧ H t (M s t d) = H t d := by
  have ht : t-s ≠ 0 := sub_ne_zero.mpr hne.symm
  constructor
  · simp [M,H]
  · simp only [M,H]
    field_simp
    ring

variable [DecidableEq F]

-- Formula (3), including the point at infinity at each vanishing denominator.
-- Option.none denotes the direction at infinity.
def requested (b : ℕ) (lam t : F) : Option F × F :=
  let d := lam*t-t^b
  if t = 0 then (none,lam)
  else if d = 0 then (none,t^(b-1))
  else (some d⁻¹,H d⁻¹ (t⁻¹,t^(b-1)))

def letter (lam d : F) : Option F × F :=
  if d = 0 then (none,lam) else (some d⁻¹,lam/d)

theorem attachment (b : ℕ) (hb : 0 < b) (lam t : F) :
    requested b lam t = letter lam (lam*t-t^b) := by
  by_cases ht : t = 0
  · simp [ht, requested,letter,zero_pow hb.ne']
  have hp : t^b = t^(b-1)*t := by rw [← pow_succ, Nat.sub_add_cancel hb]
  by_cases hz : lam*t-t^b = 0
  · have he : lam = t^(b-1) :=
      mul_right_cancel₀ ht ((sub_eq_zero.mp hz).trans hp)
    simp [requested,letter,ht,hz,← he]
  · simp only [requested,letter,if_neg ht,if_neg hz, Prod.mk.injEq, true_and,H]
    rw [eq_div_iff hz,add_mul,mul_comm _ (t^(b-1)),mul_assoc (t^(b-1)),
        inv_mul_cancel₀ hz, hp]
    field_simp
    ring

end Field

#print axioms reindex
#print axioms projection
#print axioms attachment
end Plane
