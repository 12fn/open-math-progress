import Witness
import Field
namespace Witness

variable {K : Type} [Field K] [CharP K 3] {i : K} (hi : i^2 = -1)

def value (i a b c d : K) (y : Quad) : K :=
  a * num i y.1 + b * num i y.2.1 + c * num i y.2.2.1 + d * num i y.2.2.2

include hi
lemma product (x y : ℕ) :
    num i x * num i y = (re x y : K) + im x y * i := by
  have f : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  unfold num re im
  push_cast
  linear_combination (↑(x/3) * ↑(y/3))*hi - (↑(x/3) * ↑(y/3))*f

lemma hits (a b c d : ℕ) (y : Quad) :
    value i (num i a) (num i b) (num i c) (num i d) y = 0 ↔ hit (a,b,c,d) y = true := by
  rcases y with ⟨p,q,r,s⟩
  let A := re a p + re b q + re c r + re d s
  let B := im a p + im b q + im c r + im d s
  have e : value i (num i a) (num i b) (num i c) (num i d) (p,q,r,s) =
      (A : K) + B*i := by
    simp only [value, product hi]
    unfold A B
    push_cast
    ring
  rw [e]
  simp only [hit, Bool.and_eq_true, beq_iff_eq]
  change _ ↔ A%3 = 0 ∧ B%3 = 0
  constructor
  · exact parts hi _ _
  · rintro ⟨u,v⟩
    rw [← Nat.dvd_iff_mod_eq_zero, ← CharP.cast_eq_zero_iff K 3] at u v
    simp [u,v]

theorem distance [Fintype K] [DecidableEq K] (size : Fintype.card K = 9)
    (a b c d : K) (h : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0)) :
    columns.countP (fun v => decide (value i a b c d v = 0)) ≤ 6 := by
  obtain ⟨u,rfl⟩ := represent hi size a
  obtain ⟨v,rfl⟩ := represent hi size b
  obtain ⟨w,rfl⟩ := represent hi size c
  obtain ⟨z,rfl⟩ := represent hi size d
  have hn : (u.val,v.val,w.val,z.val) ≠ ((0,0,0,0) : Quad) := by
    intro e
    simp only [Prod.mk.injEq] at e
    exact h (by simp [e.1,e.2.1,e.2.2.1,e.2.2.2,num])
  refine le_trans (le_of_eq (List.countP_congr ?_)) (checked u v w z hn)
  intro y _
  exact decide_eq_true_iff.trans (hits hi _ _ _ _ _)
#print axioms distance
end Witness
