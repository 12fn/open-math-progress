import Mathlib

/-!
# A conjecture on the inner pentagon of a convex pentagon

R. D. Mabry and Yu. G. Nikonorov, *The Popoviciu problem for pentagons*, arXiv 2612.31904v1 (2026), Conjecture 1.

`P 0, …, P 4` are the vertices A, B, C, D, E of a convex pentagon. For `k > 0` the point `divPoint k P i` lies on the side
from `P (i+1)` to `P (i+2)` and divides it in the ratio `k : 1`. The five lines from `P i` to `divPoint k P i`
(AB₁, BC₁, CD₁, DE₁, EA₁ in the paper) bound an inner pentagon `Q`. The conjecture says that
area Q ≤ M(k) · area P for every `k > 0`, where M(k) is the largest root of the cubic polynomial (7) of the paper.

The authors prove this for `k = 1`. Here it is shown that it fails for every real number `k ≥ 6`,
always for the pentagon (2,-1), (2,0), (0,2), (-1,2), (0,0).
-/

namespace PentagonRatio

/-- The determinant of two vectors in the plane. -/
def det (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- `P 0, …, P 4` are the vertices of a strictly convex pentagon, counterclockwise:
every side has the other three vertices strictly on its left. -/
def IsConvexPentagon (P : Fin 5 → ℝ × ℝ) : Prop :=
  ∀ i j : Fin 5, j ≠ i → j ≠ i + 1 → 0 < det (P (i + 1) - P i) (P j - P i)

/-- The area of a pentagon (shoelace formula). -/
noncomputable def area (P : Fin 5 → ℝ × ℝ) : ℝ := |∑ i, det (P i) (P (i + 1))| / 2

/-- The point X on the side from `P (i+1)` to `P (i+2)` with |P (i+1) X| : |X P (i+2)| = k. -/
noncomputable def divPoint (k : ℝ) (P : Fin 5 → ℝ × ℝ) (i : Fin 5) : ℝ × ℝ :=
  P (i + 1) + (k / (k + 1)) • (P (i + 2) - P (i + 1))

/-- The point `X` lies on the line through `U` and `V`. -/
def OnLine (X U V : ℝ × ℝ) : Prop := det (V - U) (X - U) = 0

/-- `Q` is the inner pentagon: `Q i` is on the line from `P i` to `divPoint k P i`, and on the next such line. -/
def IsInnerPentagon (k : ℝ) (P Q : Fin 5 → ℝ × ℝ) : Prop :=
  ∀ i, OnLine (Q i) (P i) (divPoint k P i) ∧ OnLine (Q i) (P (i + 1)) (divPoint k P (i + 1))

/-- The polynomial (7) of the paper. -/
noncomputable def poly7 (k x : ℝ) : ℝ :=
  x ^ 3 + (11 * k ^ 2 + 5 * k - 3) / (k + 1) ^ 2 * x ^ 2
    - (k ^ 4 + 10 * k ^ 3 + 19 * k ^ 2 + 10 * k - 3) / (k + 1) ^ 4 * x
    + (k ^ 3 + 8 * k ^ 2 + 5 * k - 1) / (k + 1) ^ 6

/-- `M` is the number M(k) of the paper: the largest root of the polynomial (7). -/
def IsLargestRoot (k M : ℝ) : Prop := IsGreatest {x | poly7 k x = 0} M

/-- The inequality of Conjecture 1 for one value of `k`. -/
def ConjectureFor (k : ℝ) : Prop :=
  ∀ M, IsLargestRoot k M → ∀ P Q, IsConvexPentagon P → IsInnerPentagon k P Q → area Q ≤ M * area P

/-- The pentagon of the counterexample. -/
def pent : Fin 5 → ℝ × ℝ := ![(2, -1), (2, 0), (0, 2), (-1, 2), (0, 0)]

/-- Its inner pentagon. -/
noncomputable def inner (k : ℝ) : Fin 5 → ℝ × ℝ :=
  ![(2 * (2 * k ^ 2 + 3 * k + 2) / (5 * k ^ 2 + 5 * k + 2), 4 * k * (k + 1) / (5 * k ^ 2 + 5 * k + 2)),
    (-k / (3 * k ^ 2 + 3 * k + 1), 2 * (k + 1) * (2 * k + 1) / (3 * k ^ 2 + 3 * k + 1)),
    (-(3 * k + 2) / (6 * k ^ 2 + 5 * k + 2), 2 * (3 * k ^ 2 + 3 * k + 2) / (6 * k ^ 2 + 5 * k + 2)),
    (6 * k * (k + 1) / (6 * k ^ 2 + 7 * k + 3), -3 * k / (6 * k ^ 2 + 7 * k + 3)),
    (2 * (k + 1) * (2 * k + 1) / (3 * k ^ 2 + 3 * k + 1), -(2 * k + 1) / (3 * k ^ 2 + 3 * k + 1))]

/-- The area of the inner pentagon, divided by 4. -/
noncomputable def ratio (k : ℝ) : ℝ :=
  (612 * k ^ 8 + 3924 * k ^ 7 + 10441 * k ^ 6 + 15604 * k ^ 5 + 14694 * k ^ 4 + 9053 * k ^ 3 + 3608 * k ^ 2
    + 860 * k + 96) /
  (8 * (3 * k ^ 2 + 3 * k + 1) * (5 * k ^ 2 + 5 * k + 2) * (6 * k ^ 2 + 5 * k + 2) * (6 * k ^ 2 + 7 * k + 3))

theorem pent_convex : IsConvexPentagon pent := by
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp_all [pent, det] <;> norm_num

theorem inner_isInner {k : ℝ} (hk : 0 < k) : IsInnerPentagon k pent (inner k) := by
  have h1 : 5 * k ^ 2 + 5 * k + 2 ≠ 0 := by positivity
  have h2 : 3 * k ^ 2 + 3 * k + 1 ≠ 0 := by positivity
  have h3 : 6 * k ^ 2 + 5 * k + 2 ≠ 0 := by positivity
  have h4 : 6 * k ^ 2 + 7 * k + 3 ≠ 0 := by positivity
  have h5 : k + 1 ≠ 0 := by positivity
  intro i
  fin_cases i <;> constructor <;> simp [OnLine, det, divPoint, pent, inner] <;> field_simp <;> ring

theorem area_pent : area pent = 4 := by
  simp [area, Fin.sum_univ_five, det, pent]; norm_num

theorem ratio_pos {k : ℝ} (hk : 0 < k) : 0 < ratio k := by unfold ratio; positivity

theorem area_inner {k : ℝ} (hk : 0 < k) : area (inner k) = 4 * ratio k := by
  have h1 : 5 * k ^ 2 + 5 * k + 2 ≠ 0 := by positivity
  have h2 : 3 * k ^ 2 + 3 * k + 1 ≠ 0 := by positivity
  have h3 : 6 * k ^ 2 + 5 * k + 2 ≠ 0 := by positivity
  have h4 : 6 * k ^ 2 + 7 * k + 3 ≠ 0 := by positivity
  have h : ∑ i, det (inner k i) (inner k (i + 1)) = 8 * ratio k := by
    simp [Fin.sum_univ_five, det, inner, ratio]
    field_simp
    ring
  rw [area, h, abs_of_pos (by have := ratio_pos hk; positivity)]
  ring

/-- A simple function between M(k) and the ratio of the example. -/
theorem lt_ratio {k : ℝ} (hk : 6 ≤ k) : (7 * k + 17) / (50 * k) < ratio k := by
  obtain ⟨z, rfl⟩ : ∃ z, k = z + 6 := ⟨k - 6, by ring⟩
  have hz : 0 ≤ z := by linarith
  unfold ratio
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  ring_nf
  positivity

theorem poly7_pos {k x : ℝ} (hk : 6 ≤ k) (hx : (7 * k + 17) / (50 * k) ≤ x) : 0 < poly7 k x := by
  obtain ⟨z, rfl⟩ : ∃ z, k = z + 6 := ⟨k - 6, by ring⟩
  obtain ⟨d, rfl⟩ : ∃ d, x = (7 * (z + 6) + 17) / (50 * (z + 6)) + d := ⟨_, (add_sub_cancel _ _).symm⟩
  have hz : 0 ≤ z := by linarith
  have hd : 0 ≤ d := by linarith
  have h1 : z + 6 ≠ 0 := by positivity
  have h2 : z + 6 + 1 ≠ 0 := by positivity
  have key : poly7 (z + 6) ((7 * (z + 6) + 17) / (50 * (z + 6)) + d)
      * (125000 * (z + 6) ^ 3 * (z + 6 + 1) ^ 6) = (125000 * z ^ 9 * d ^ 3 + 1427500 * z ^ 9 * d ^ 2 + 267350 * z ^ 9 * d ^ 1 + 9793 * z ^ 9 + 7500000 * z ^
        8 * d ^ 3 + 83652500 * z ^ 8 * d ^ 2 + 15666700 * z ^ 8 * d ^ 1 + 531829 * z ^ 8 + 199875000 * z ^ 7 * d
        ^ 3 + 2177207500 * z ^ 7 * d ^ 2 + 407953800 * z ^ 7 * d ^ 1 + 12597672 * z ^ 7 + 3105250000 * z ^ 6 * d
        ^ 3 + 33032267500 * z ^ 6 * d ^ 2 + 6195742000 * z ^ 6 * d ^ 1 + 170046106 * z ^ 6 + 30993375000 * z ^ 5
        * d ^ 3 + 321953322500 * z ^ 5 * d ^ 2 + 60483556300 * z ^ 5 * d ^ 1 + 1431715278 * z ^ 5 + 206094000000
        * z ^ 4 * d ^ 3 + 2090540717500 * z ^ 4 * d ^ 2 + 393598633200 * z ^ 4 * d ^ 1 + 7712673976 * z ^ 4 +
        913023125000 * z ^ 3 * d ^ 3 + 9043507042500 * z ^ 3 * d ^ 2 + 1707494608400 * z ^ 3 * d ^ 1 +
        26063854228 * z ^ 3 + 2598482250000 * z ^ 2 * d ^ 3 + 25132466152500 * z ^ 2 * d ^ 2 + 4761875553600 * z
        ^ 2 * d ^ 1 + 51096537154 * z ^ 2 + 4310995500000 * z ^ 1 * d ^ 3 + 40715307360000 * z ^ 1 * d ^ 2 +
        7746933153750 * z ^ 1 * d ^ 1 + 46858071117 * z ^ 1 + 3176523000000 * d ^ 3 + 29295969570000 * d ^ 2 +
        5601867812100 * d ^ 1 + 7151302871) := by
    unfold poly7
    field_simp
    ring
  have hpos : (0 : ℝ) < (125000 * z ^ 9 * d ^ 3 + 1427500 * z ^ 9 * d ^ 2 + 267350 * z ^ 9 * d ^ 1 + 9793 * z ^ 9 + 7500000 * z ^
        8 * d ^ 3 + 83652500 * z ^ 8 * d ^ 2 + 15666700 * z ^ 8 * d ^ 1 + 531829 * z ^ 8 + 199875000 * z ^ 7 * d
        ^ 3 + 2177207500 * z ^ 7 * d ^ 2 + 407953800 * z ^ 7 * d ^ 1 + 12597672 * z ^ 7 + 3105250000 * z ^ 6 * d
        ^ 3 + 33032267500 * z ^ 6 * d ^ 2 + 6195742000 * z ^ 6 * d ^ 1 + 170046106 * z ^ 6 + 30993375000 * z ^ 5
        * d ^ 3 + 321953322500 * z ^ 5 * d ^ 2 + 60483556300 * z ^ 5 * d ^ 1 + 1431715278 * z ^ 5 + 206094000000
        * z ^ 4 * d ^ 3 + 2090540717500 * z ^ 4 * d ^ 2 + 393598633200 * z ^ 4 * d ^ 1 + 7712673976 * z ^ 4 +
        913023125000 * z ^ 3 * d ^ 3 + 9043507042500 * z ^ 3 * d ^ 2 + 1707494608400 * z ^ 3 * d ^ 1 +
        26063854228 * z ^ 3 + 2598482250000 * z ^ 2 * d ^ 3 + 25132466152500 * z ^ 2 * d ^ 2 + 4761875553600 * z
        ^ 2 * d ^ 1 + 51096537154 * z ^ 2 + 4310995500000 * z ^ 1 * d ^ 3 + 40715307360000 * z ^ 1 * d ^ 2 +
        7746933153750 * z ^ 1 * d ^ 1 + 46858071117 * z ^ 1 + 3176523000000 * d ^ 3 + 29295969570000 * d ^ 2 +
        5601867812100 * d ^ 1 + 7151302871) := by positivity
  rw [← key] at hpos
  exact pos_of_mul_pos_left hpos (by positivity)

/-- Every real root of the polynomial (7) is smaller than the ratio of the example. -/
theorem root_lt_ratio {k x : ℝ} (hk : 6 ≤ k) (hx : poly7 k x = 0) : x < ratio k := by
  by_contra h
  have := poly7_pos hk ((lt_ratio hk).le.trans (not_lt.mp h))
  linarith

/-- The number M(k) exists for `k ≥ 6`. (The paper shows this for all `k > 0`.) -/
theorem exists_largestRoot {k : ℝ} (hk : 6 ≤ k) : ∃ M, IsLargestRoot k M := by
  have hc : Continuous (poly7 k) := by unfold poly7; fun_prop
  have hneg : poly7 k (1 / (k + 1) ^ 2) ≤ 0 := by
    have h : poly7 k (1 / (k + 1) ^ 2) = -(k ^ 4 + 9 * k ^ 3) / (k + 1) ^ 6 := by
      have : k + 1 ≠ 0 := by positivity
      unfold poly7; field_simp; ring
    rw [h]
    exact div_nonpos_of_nonpos_of_nonneg (by have : 0 < k := by linarith
                                             nlinarith [pow_pos this 3, pow_pos this 4]) (by positivity)
  have hpos : 0 < poly7 k (max (ratio k) (1 / (k + 1) ^ 2)) :=
    poly7_pos hk ((lt_ratio hk).le.trans (le_max_left _ _))
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (le_max_right (ratio k) (1 / (k + 1) ^ 2)) hc.continuousOn
    ⟨hneg, hpos.le⟩
  exact ⟨_, (isClosed_singleton.preimage hc).isGreatest_csSup ⟨x, hx⟩ ⟨ratio k, fun y hy => (root_lt_ratio hk hy).le⟩⟩

/-- **For every `k ≥ 6` the inner pentagon of (2,-1), (2,0), (0,2), (-1,2), (0,0) is larger than M(k) allows.** -/
theorem counterexample {k : ℝ} (hk : 6 ≤ k) :
    ∃ P Q, IsConvexPentagon P ∧ IsInnerPentagon k P Q ∧ ∀ M, IsLargestRoot k M → M * area P < area Q := by
  have h0 : 0 < k := by linarith
  refine ⟨pent, inner k, pent_convex, inner_isInner h0, fun M hM => ?_⟩
  rw [area_pent, area_inner h0]
  linarith [root_lt_ratio hk hM.1]

theorem not_conjectureFor {k : ℝ} (hk : 6 ≤ k) : ¬ ConjectureFor k := by
  intro h
  obtain ⟨M, hM⟩ := exists_largestRoot hk
  obtain ⟨P, Q, hP, hQ, hlt⟩ := counterexample hk
  exact absurd (h M hM P Q hP hQ) (not_le.mpr (hlt M hM))

/-- **The inequality of Conjecture 1 does not hold for all `k > 0`.** -/
theorem conjecture_false : ¬ ∀ k : ℝ, 0 < k → ConjectureFor k :=
  fun h => not_conjectureFor le_rfl (h 6 (by norm_num))

end PentagonRatio

#print axioms PentagonRatio.not_conjectureFor
#print axioms PentagonRatio.conjecture_false
