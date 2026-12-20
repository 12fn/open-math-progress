import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fin.VecNotation

/-! Integer sufficient conditions for a common real zero. The first
coordinate is homogeneous. X and R are in units of 10⁻²⁴. -/
namespace Lift
abbrev I := Fin 82
abbrev J := Fin 71
abbrev Poly := List (ℤ × I × I)
abbrev Space := J → ℝ
abbrev Dir := I → J → ℤ
abbrev Start := I → ℤ

def bil {K : Type} [Ring K] (x y : I → K) : Poly → K
  | [] => 0
  | (a,i,j) :: tail => a * x i * y j + bil x y tail

def mass : Poly → ℤ
  | [] => 0
  | (a,_,_) :: tail => |a| + mass tail

def slope (X : Start) (R : Dir) (k : J) : Poly → ℤ
  | [] => 0
  | (a,i,j) :: tail =>
      a * (X i * R j k + R i k * X j) + slope X R k tail

def err (X : Start) (R : Dir) (i k : J) (p : Poly) : ℤ :=
  slope X R k p - if i = k then 10^33 else 0

def shift (R : Dir) (z : Space) (i : I) : ℝ := ∑ k, (R i k : ℝ) * z k
def pt (X : Start) (R : Dir) (z : Space) (i : I) : ℝ := X i + shift R z i

def remQ (X : Start) (R : Dir) (i : J) (p : Poly) (z : Space) : ℝ :=
  (bil X X p : ℤ) + (∑ k, (err X R i k p : ℝ) * z k) +
    bil (shift R z) (shift R z) p

theorem expandQ (X : Start) (R : Dir) (z : Space) (p : Poly) :
    bil (pt X R z) (pt X R z) p =
    (bil X X p : ℤ) + (∑ k, (slope X R k p : ℝ) * z k) +
    bil (shift R z) (shift R z) p := by
  induction p with
  | nil => simp [slope, bil]
  | cons v p ih =>
    obtain ⟨a,i,j⟩ := v
    simp only [bil, ih, slope, Int.cast_add, Int.cast_mul, Int.cast_id,
      add_mul, Finset.sum_add_distrib, pt, shift]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    simp only [Finset.mul_sum, Finset.sum_mul]
    ring_nf

theorem identityQ (X : Start) (R : Dir) (z : Space) (p : Poly) (i : J) :
    bil (pt X R z) (pt X R z) p = remQ X R i p z + 10^33 * z i := by
  rw [expandQ, remQ]
  simp only [err, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, apply_ite (Int.cast : ℤ → ℝ),
    ite_mul, Int.cast_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  push_cast
  ring

theorem diffQ (u v : I → ℝ) (p : Poly) :
    bil u u p - bil v v p =
    bil (u - v) u p + bil v (u - v) p := by
  induction p with
  | nil => simp [bil]
  | cons a p ih =>
    obtain ⟨a,i,j⟩ := a
    simp only [bil, Pi.sub_apply]
    linear_combination ih

theorem boundQ (u v : I → ℝ) {A B : ℝ} (hu : ∀ i, |u i| ≤ A)
    (hv : ∀ i, |v i| ≤ B) (p : Poly) :
    |bil u v p| ≤ (mass p : ℝ) * A * B := by
  induction p with
  | nil => simp [bil, mass]
  | cons c p ih =>
    obtain ⟨a,i,j⟩ := c
    simp only [bil, mass, Int.cast_add, Int.cast_abs, add_mul]
    apply le_trans (abs_add_le _ _)
    refine add_le_add ?_ ih
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)) (hv j)
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hu i)))

theorem linLip (f : J → ℤ) {B : ℝ} (hf : ∀ k, |(f k : ℝ)| ≤ B) (x y : Space) :
    |(∑ k, (f k : ℝ) * x k) - (∑ k, (f k : ℝ) * y k)| ≤ 71 * B * dist x y := by
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have aux (k : J) : |(f k : ℝ) * x k - (f k : ℝ) * y k| ≤ B * dist x y := by
    rw [← mul_sub, abs_mul, ← Real.dist_eq]
    exact mul_le_mul (hf k) (dist_le_pi_dist x y k) dist_nonneg
      ((abs_nonneg _).trans (hf k))
  apply (Finset.sum_le_sum (fun k _ => aux k)).trans
  simp [J, mul_assoc]

def Box := Metric.closedBall (0 : Space) 1

theorem shiftLip (R : Dir) (hr : ∀ i k, |R i k| ≤ (10:ℤ)^10) (x y : Space) (i : I) :
    |(shift R x - shift R y) i| ≤ 71 * 10^10 * dist x y := by
  apply linLip
  intro k
  exact_mod_cast hr i k

theorem shiftBound (R : Dir) (hr : ∀ i k, |R i k| ≤ (10:ℤ)^10) (x : Space)
    (hx : x ∈ Box) (i : I) : |shift R x i| ≤ 71 * 10^10 := by
  have h := shiftLip R hr x 0 i
  simp only [Pi.sub_apply, shift, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (by norm_num) (Metric.mem_closedBall.mp hx))

def Good (X : Start) (R : Dir) (F : J → Poly) : Prop :=
  (∀ i k, |R i k| ≤ (10:ℤ)^10) ∧
  ∀ j, mass (F j) ≤ 64 ∧ |bil X X (F j)| ≤ 10^30 ∧ ∀ k, |err X R j k (F j)| ≤ 10^29

noncomputable def step (X : Start) (R : Dir) (F : J → Poly) (x : Space) : Space :=
  fun j => -remQ X R j (F j) x / 10^33

variable {X : Start} {R : Dir} {F : J → Poly}

theorem stepLip (h : Good X R F) (x y : Space) (hx : x ∈ Box) (hy : y ∈ Box) :
    dist (step X R F x) (step X R F y) ≤ (1/2 : ℝ) * dist x y := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  obtain ⟨hm,_,he⟩ := h.2 j
  have m : (mass (F j) : ℝ) ≤ 64 := by exact_mod_cast hm
  have aux := linLip (fun k => err X R j k (F j)) (B:=10^29)
    (fun k => by exact_mod_cast he k) x y
  have h₁ := boundQ _ _ (shiftLip R h.1 x y) (shiftBound R h.1 x hx) (F j)
  have h₂ := boundQ _ _ (shiftBound R h.1 y hy) (shiftLip R h.1 x y) (F j)
  have md := mul_le_mul_of_nonneg_right m (dist_nonneg (x:=x) (y:=y))
  rw [Real.dist_eq, step, step, ← sub_div, abs_div, neg_sub_neg, abs_sub_comm,
      abs_of_pos (by norm_num : (0:ℝ) < 10^33), div_le_iff₀ (by norm_num)]
  unfold remQ
  rw [add_sub_add_comm, add_sub_add_left_eq_sub, diffQ]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add aux ((abs_add_le _ _).trans (add_le_add h₁ h₂)))
  linarith [dist_nonneg (x:=x) (y:=y)]

theorem stepMaps (h : Good X R F) : Set.MapsTo (step X R F) Box Box := by
  have hz : (0:Space) ∈ Box := Metric.mem_closedBall_self (by norm_num)
  have h0 : dist (step X R F 0) 0 ≤ (1/2:ℝ) := by
    apply (dist_pi_le_iff (by norm_num)).mpr
    intro j
    have aux : |((bil X X (F j) : ℤ) : ℝ)| ≤ 10^30 := by exact_mod_cast (h.2 j).2.1
    have zer : shift R 0 = 0 := by ext i; simp [shift]
    have zeroQ : bil (0 : I → ℝ) 0 (F j) = 0 := by
      induction F j with
      | nil => rfl
      | cons v t ih => obtain ⟨a,i,k⟩ := v; simp [bil, ih]
    simp only [step, Real.dist_eq, Pi.zero_apply, sub_zero, remQ, zer, zeroQ, mul_zero,
      Finset.sum_const_zero, add_zero, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0:ℝ) < 10^33)]
    rw [div_le_iff₀ (by norm_num)]
    linarith
  intro x hx
  apply Metric.mem_closedBall.mpr
  apply (dist_triangle _ (step X R F 0) _).trans
  linarith [stepLip h x 0 hx hz, Metric.mem_closedBall.mp hx]

theorem root (h : Good X R F) :
    ∃ z ∈ Box, ∀ j, bil (pt X R z) (pt X R z) (F j) = 0 := by
  have hc : ContractingWith (1/2) (Set.MapsTo.restrict _ _ _ (stepMaps h)) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    simpa using! stepLip h x.val y.val x.property y.property
  have hz : (0:Space) ∈ Box := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨z,hz,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    (show IsComplete Box from Metric.isClosed_closedBall.isComplete) (stepMaps h) hc hz (edist_ne_top 0 (step X R F 0))
  refine ⟨z,hz,fun j => ?_⟩
  have eq := congrFun hfix j
  change -remQ X R j (F j) z / 10^33 = z j at eq
  rw [div_eq_iff (by norm_num)] at eq
  rw [identityQ X R z (F j) j]
  linarith

def allFin {n : ℕ} (f : Fin n → Bool) : Bool := (List.finRange n).all f
@[simp] theorem allFin_eq {n : ℕ} (f : Fin n → Bool) :
    allFin f = true ↔ ∀ i, f i = true := by
  simp [allFin, List.all_eq_true, List.mem_finRange]

def small (r : J → ℤ) : Bool := allFin fun k => decide (|r k| ≤ 10^10)
def valid (x : Start) (r : Dir) (j : J) (p : Poly) : Bool :=
  decide (mass p ≤ 64) && decide (|bil x x p| ≤ 10^30) &&
  allFin fun k => decide (|err x r j k p| ≤ 10^29)

theorem good_of_check (hr : allFin (fun i => small (R i)) = true)
    (hf : allFin (fun j => valid X R j (F j)) = true) : Good X R F := by
  simp [small] at hr
  simp [valid] at hf
  exact ⟨hr, fun j => ⟨(hf j).1.1, (hf j).1.2, (hf j).2⟩⟩
end Lift
