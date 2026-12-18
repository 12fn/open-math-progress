/-
Step Theorem, elementary lemmas over ℚ: the 2 x 2 perturbation (Neumann) bound of Step 2 and the
normalisation bound (7.1) of Step 1.
-/
import Cup.StepArithDefs

namespace Cup

open Finset

theorem abs_lin2 (p q x y X : ℚ) (hx : |x| ≤ X) (hy : |y| ≤ X) : |p * x + q * y| ≤ (|p| + |q|) * X := by
  have h1 : |p * x| ≤ |p| * X := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h2 : |q * y| ≤ |q| * X := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have := abs_add_le (p * x) (q * y)
  linarith

/-- If `Inv` is the inverse of `M0 = (a0 b0; c0 d0)` with `||Inv|| ≤ ninv`, and `M = (a b; c d)` differs from `M0`
by a matrix of norm `≤ dM` (maximum absolute row sums), then `||v|| (1 - ninv dM) ≤ ninv ||M v||`. -/
theorem solve2_key (a b c d a0 b0 c0 d0 i11 i12 i21 i22 ninv dM : ℚ)
    (h11 : i11 * a0 + i12 * c0 = 1) (h12 : i11 * b0 + i12 * d0 = 0)
    (h21 : i21 * a0 + i22 * c0 = 0) (h22 : i21 * b0 + i22 * d0 = 1)
    (hn1 : |i11| + |i12| ≤ ninv) (hn2 : |i21| + |i22| ≤ ninv)
    (hd1 : |a - a0| + |b - b0| ≤ dM) (hd2 : |c - c0| + |d - d0| ≤ dM)
    (x y T : ℚ) (h1 : |a * x + b * y| ≤ T) (h2 : |c * x + d * y| ≤ T) :
    max |x| |y| * (1 - ninv * dM) ≤ ninv * T := by
  obtain ⟨X, hXdef⟩ : ∃ X, X = max |x| |y| := ⟨_, rfl⟩
  rw [← hXdef]
  have hx : |x| ≤ X := by rw [hXdef]; exact le_max_left _ _
  have hy : |y| ≤ X := by rw [hXdef]; exact le_max_right _ _
  have hX0 : 0 ≤ X := (abs_nonneg x).trans hx
  have hp : |a0 * x + b0 * y| ≤ T + dM * X := by
    have e : a0 * x + b0 * y = (a * x + b * y) + ((a0 - a) * x + (b0 - b) * y) := by ring
    have t1 := abs_add_le (a * x + b * y) ((a0 - a) * x + (b0 - b) * y)
    have t2 := abs_lin2 (a0 - a) (b0 - b) x y X hx hy
    rw [abs_sub_comm a0 a, abs_sub_comm b0 b] at t2
    have t3 : (|a - a0| + |b - b0|) * X ≤ dM * X := mul_le_mul_of_nonneg_right hd1 hX0
    rw [e]; linarith
  have hq : |c0 * x + d0 * y| ≤ T + dM * X := by
    have e : c0 * x + d0 * y = (c * x + d * y) + ((c0 - c) * x + (d0 - d) * y) := by ring
    have t1 := abs_add_le (c * x + d * y) ((c0 - c) * x + (d0 - d) * y)
    have t2 := abs_lin2 (c0 - c) (d0 - d) x y X hx hy
    rw [abs_sub_comm c0 c, abs_sub_comm d0 d] at t2
    have t3 : (|c - c0| + |d - d0|) * X ≤ dM * X := mul_le_mul_of_nonneg_right hd2 hX0
    rw [e]; linarith
  have hW : 0 ≤ T + dM * X := (abs_nonneg _).trans hp
  have ex : x = i11 * (a0 * x + b0 * y) + i12 * (c0 * x + d0 * y) := by
    linear_combination (-x) * h11 + (-y) * h12
  have ey : y = i21 * (a0 * x + b0 * y) + i22 * (c0 * x + d0 * y) := by
    linear_combination (-x) * h21 + (-y) * h22
  have bx : |x| ≤ ninv * (T + dM * X) := by
    have t := abs_lin2 i11 i12 _ _ _ hp hq
    rw [← ex] at t
    exact t.trans (mul_le_mul_of_nonneg_right hn1 hW)
  have by' : |y| ≤ ninv * (T + dM * X) := by
    have t := abs_lin2 i21 i22 _ _ _ hp hq
    rw [← ey] at t
    exact t.trans (mul_le_mul_of_nonneg_right hn2 hW)
  have hXle : X ≤ ninv * (T + dM * X) := by
    calc X = max |x| |y| := hXdef
      _ ≤ _ := max_le bx by'
  have e2 : X * (1 - ninv * dM) = X - ninv * (dM * X) := by ring
  have e3 : ninv * (T + dM * X) = ninv * T + ninv * (dM * X) := by ring
  linarith

/-- Step 2 of Theorem 7.2: solvability of the perturbed 2 x 2 system, with the bound `mu = ninv / (1 - ninv dM)`. -/
theorem solve2 (a b c d a0 b0 c0 d0 e1 e2 i11 i12 i21 i22 ninv dM : ℚ)
    (h11 : i11 * a0 + i12 * c0 = 1) (h12 : i11 * b0 + i12 * d0 = 0)
    (h21 : i21 * a0 + i22 * c0 = 0) (h22 : i21 * b0 + i22 * d0 = 1)
    (hn1 : |i11| + |i12| ≤ ninv) (hn2 : |i21| + |i22| ≤ ninv)
    (hd1 : |a - a0| + |b - b0| ≤ dM) (hd2 : |c - c0| + |d - d0| ≤ dM)
    (hlt : ninv * dM < 1) :
    ∃ α β : ℚ, a * α + b * β = -e1 ∧ c * α + d * β = -e2 ∧
      |α| ≤ ninv / (1 - ninv * dM) * max |e1| |e2| ∧ |β| ≤ ninv / (1 - ninv * dM) * max |e1| |e2| := by
  have key := solve2_key a b c d a0 b0 c0 d0 i11 i12 i21 i22 ninv dM h11 h12 h21 h22 hn1 hn2 hd1 hd2
  have hpos : 0 < 1 - ninv * dM := by linarith
  have nonpos : ∀ z : ℚ, z * (1 - ninv * dM) ≤ ninv * 0 → z ≤ 0 := by
    intro z hz
    by_contra hh
    rw [not_le] at hh
    have := mul_pos hh hpos
    linarith
  have hdet : a * d - b * c ≠ 0 := by
    intro h0
    have k1 := nonpos _ (key d (-c) 0 (by rw [show a * d + b * (-c) = 0 by linarith]; simp)
      (by rw [show c * d + d * (-c) = 0 by ring]; simp))
    have k2 := nonpos _ (key (-b) a 0 (by rw [show a * (-b) + b * a = 0 by ring]; simp)
      (by rw [show c * (-b) + d * a = 0 by linarith]; simp))
    have hd0 : d = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans k1)
    have hc0 : c = 0 := by
      have := abs_nonpos_iff.mp ((le_max_right _ _).trans k1); linarith
    have ha0 : a = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans k2)
    have k3 := nonpos _ (key 1 0 0 (by rw [ha0]; simp) (by rw [hc0]; simp))
    have : (1 : ℚ) ≤ max |(1 : ℚ)| |(0 : ℚ)| := by simp
    linarith
  obtain ⟨α, hα⟩ : ∃ α, α = (-e1 * d + e2 * b) / (a * d - b * c) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (-e2 * a + e1 * c) / (a * d - b * c) := ⟨_, rfl⟩
  have q1 : a * α + b * β = -e1 := by
    rw [hα, hβ, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]; ring
  have q2 : c * α + d * β = -e2 := by
    rw [hα, hβ, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]; ring
  have k := key α β (max |e1| |e2|) (by rw [q1, abs_neg]; exact le_max_left _ _)
    (by rw [q2, abs_neg]; exact le_max_right _ _)
  refine ⟨α, β, q1, q2, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le).trans k
  · rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le).trans k

/-- Step 1 of Theorem 7.2, inequality (7.1): if the kind distribution of a class is within `eps` of uniform, then
`g = n * v0 / Mass` is within `eta` of `1/4`.  (`x` is any one of the four entries.) -/
theorem g_bound_one (n0 n1 n2 n3 x v0 c Mass : ℚ) (h0 : 0 ≤ n0) (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) (h3 : 0 ≤ n3)
    (hv : 1002 ≤ v0) (hc0 : 0 ≤ c) (hc5 : c ≤ 5) (hM : 0 < Mass)
    (hmass : n0 * (v0 + c - 0) + n1 * (v0 + c - 1) + n2 * (v0 + c - 2) + n3 * (v0 + c - 3) = Mass)
    (g0 : 5000 * |4 * n0 - (n0 + n1 + n2 + n3)| ≤ 4 * (n0 + n1 + n2 + n3))
    (g1 : 5000 * |4 * n1 - (n0 + n1 + n2 + n3)| ≤ 4 * (n0 + n1 + n2 + n3))
    (g2 : 5000 * |4 * n2 - (n0 + n1 + n2 + n3)| ≤ 4 * (n0 + n1 + n2 + n3))
    (g3 : 5000 * |4 * n3 - (n0 + n1 + n2 + n3)| ≤ 4 * (n0 + n1 + n2 + n3))
    (gx : 5000 * |4 * x - (n0 + n1 + n2 + n3)| ≤ 4 * (n0 + n1 + n2 + n3)) :
    |x * v0 / Mass - 1 / 4| ≤ sEta := by
  have b0 := abs_le.mp (show |4 * n0 - (n0 + n1 + n2 + n3)| ≤ 4 * (n0 + n1 + n2 + n3) / 5000 by linarith)
  have b1 := abs_le.mp (show |4 * n1 - (n0 + n1 + n2 + n3)| ≤ 4 * (n0 + n1 + n2 + n3) / 5000 by linarith)
  have b2 := abs_le.mp (show |4 * n2 - (n0 + n1 + n2 + n3)| ≤ 4 * (n0 + n1 + n2 + n3) / 5000 by linarith)
  have b3 := abs_le.mp (show |4 * n3 - (n0 + n1 + n2 + n3)| ≤ 4 * (n0 + n1 + n2 + n3) / 5000 by linarith)
  have bx := abs_le.mp (show |4 * x - (n0 + n1 + n2 + n3)| ≤ 4 * (n0 + n1 + n2 + n3) / 5000 by linarith)
  have hS : 0 < n0 + n1 + n2 + n3 := by
    by_contra h
    have e0 : n0 = 0 := by linarith
    have e1 : n1 = 0 := by linarith
    have e2 : n2 = 0 := by linarith
    have e3 : n3 = 0 := by linarith
    rw [e0, e1, e2, e3] at hmass
    simp at hmass
    linarith
  have hv0 : (0 : ℚ) ≤ v0 := by linarith
  have a1 := mul_le_mul_of_nonneg_right bx.2 hv0
  have a2 := mul_le_mul_of_nonneg_right bx.1 hv0
  have hSc0 : 0 ≤ (n0 + n1 + n2 + n3) * c := mul_nonneg hS.le hc0
  have hSc5 : (n0 + n1 + n2 + n3) * c ≤ (n0 + n1 + n2 + n3) * 5 := mul_le_mul_of_nonneg_left hc5 hS.le
  have hSv : (n0 + n1 + n2 + n3) * 1002 ≤ (n0 + n1 + n2 + n3) * v0 := mul_le_mul_of_nonneg_left hv hS.le
  have hEta : (431 : ℚ) / 100000 ≤ 4 * sEta := by norm_num [sEta, sGam, sEps, sV]
  have a3 : (431 : ℚ) / 100000 * Mass ≤ 4 * sEta * Mass := mul_le_mul_of_nonneg_right hEta hM.le
  have key : |4 * x * v0 - Mass| ≤ 4 * sEta * Mass := by
    rw [abs_le]; constructor <;> linarith
  have e : x * v0 / Mass - 1 / 4 = (4 * x * v0 - Mass) / (4 * Mass) := by field_simp
  rw [e, abs_div, abs_of_pos (show (0 : ℚ) < 4 * Mass by linarith), div_le_iff₀ (by linarith)]
  linarith

end Cup
