import Cords
open Finset
namespace Quipu

/-- Twice the signed difference, retaining the constant as an integer. -/
def poly (m : ℕ) (R a c : ℤ) (w l : ℕ → ℤ) : ℤ :=
  2*c + (∑ j ∈ range m, (2 * w j * l j + R * (l j ^ 2 + l j))) -
  2 * (a + ∑ j ∈ range m, l j)^2

namespace Shape
variable (S : Shape) (L : ℕ → ℕ)
def core := ∑ i ∈ range (S.n+2), S.wt i * ∑ k ∈ range (S.n+2), |(i:ℤ)-k|
def prodW (i k : ℕ) := S.wt i * S.wt k * |(i:ℤ)-k|
def half := ∑ i ∈ range (S.n+2), ∑ k ∈ range (S.n+2),
    if i < k then S.prodW i k else 0
def constTerm := S.core + S.half + S.total * (S.total - 1)

theorem prodSum :
    (∑ i ∈ range (S.n+2), ∑ k ∈ range (S.n+2), S.prodW i k) = 2 * S.half := by
  have eq (i k) : S.prodW i k = (if i < k then S.prodW i k else 0) +
      (if k < i then S.prodW k i else 0) := by
    rcases lt_trichotomy i k with h|h|h
    · simp [h,not_lt.mpr h.le]
    · subst k; simp [prodW]
    simp [h,not_lt.mpr h.le,prodW,abs_sub_comm (k:ℤ) i,mul_comm (S.wt k)]
  conv_lhs => arg 2; ext i; arg 2; ext k; rw [eq]
  simp only [sum_add_distrib]
  rw [two_mul, add_comm, sum_comm]; rfl

theorem energy (ok : S.good L) : (S.tree L).energy = 2 * S.half := by
  let T := S.tree L
  have h (x : Point) :
      (∑ y ∈ T.s, T.r x * T.r y * T.d x y) =
      T.r x * ∑ k ∈ range (S.n+2), S.wt k * dist x (spine k) := by
    have g := S.collapse L ok (fun y => dist x y)
    change (∑ y ∈ T.s, T.r y * T.d x y) = _ at g
    simp only [mul_assoc,← mul_sum,g]
  unfold Tree.energy
  rw [sum_congr rfl (fun x _ => h x),S.collapse L ok,← S.prodSum]
  simp only [mul_sum,dsp,prodW]
  simp [spine,mul_assoc]

theorem size : (S.tree L).n = S.n + 2 + ∑ j ∈ range S.m, (L j : ℤ) := by
  simpa [Tree.n] using S.splitSum L (fun _ => 1)

theorem sumDepth (t : ℕ) :
    2 * (∑ h ∈ range t, ((h:ℤ)+1)) = (t:ℤ)^2+t := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ]; push_cast; linear_combination ih

theorem tau_sp (i : ℕ) :
    2 * (S.tree L).tau (spine i) =
    2 * (∑ k ∈ range (S.n+2), |(i:ℤ)-k|) +
    ∑ j ∈ range S.m, (2 * |(i:ℤ)-S.site j| * L j + ((L j:ℤ)^2+L j)) := by
  unfold Tree.tau
  rw [S.splitSum]
  change 2 * ((∑ k ∈ range (S.n+2), dist (spine i) (spine k)) +
    ∑ j ∈ range S.m, ∑ h ∈ range (L j), dist (spine i) (S.ray j h)) = _
  simp only [dsp]
  rw [mul_add,mul_sum (range S.m)]
  congr 1
  · simp [spine]
  apply sum_congr rfl; intro j hj
  simp only [ray,Nat.cast_add,Nat.cast_one]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,mul_add,sumDepth]
  ring

theorem trans_sum (ok : S.good L) :
    2 * (∑ x ∈ (S.tree L).s, (S.tree L).r x * (S.tree L).tau x) =
    2 * S.core + ∑ j ∈ range S.m,
      (2 * S.tr j * L j + S.total * ((L j:ℤ)^2 + L j)) := by
  rw [S.collapse L ok,mul_sum]
  have h (i : ℕ) :
      2 * (S.wt i * (S.tree L).tau (spine i)) =
      2 * (S.wt i * ∑ k ∈ range (S.n+2), |(i:ℤ)-k|) +
      ∑ j ∈ range S.m, (2 * (S.wt i * |(i:ℤ)-S.site j|) * L j +
        S.wt i * ((L j:ℤ)^2 + L j)) := by
    rw [mul_left_comm, S.tau_sp,mul_add,mul_sum (range S.m)]
    congr 1
    · ring
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl (fun i _ => h i),sum_add_distrib,← mul_sum, add_comm,sum_comm]
  unfold core tr total
  simp only [sum_add_distrib,← sum_mul,← mul_sum]
  ring

theorem equation (ok : S.good L) :
    (S.tree L).W2 - (S.tree L).W =
    poly S.m S.total (S.n + 1) S.constTerm S.tr (fun j => L j) := by
  have er : (S.tree L).R = S.total := by
    simpa [Tree.R,total] using S.collapse L ok (fun _ => 1)
  rw [(S.tree L).identity (S.hasN L) ((S.root L 0).mpr (by omega)),er,
    S.trans_sum L ok,S.energy L ok,S.size]
  unfold poly constTerm
  ring
end Shape
end Quipu
