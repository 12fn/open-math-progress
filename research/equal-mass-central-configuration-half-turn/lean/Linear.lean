import Edge

/-! Sum the pairwise estimates. The penalty adds the vertical coordinate of pair
zero to the matching equation to fix the freedom of rotation. -/
namespace Half
noncomputable section

def F (x : V) : V := fun i => penalty i * x i - ∑ j, force x i j

def mv (A : Mat ℝ) (x : V) : V := fun i => ∑ j, A i j * x j

lemma mv_sub (A : Mat ℝ) (x y : V) :
    mv A (x-y) = mv A x - mv A y := by
  ext i
  simp [mv, mul_sub, Finset.sum_sub_distrib]

lemma mv_defect (A B : Mat ℝ) (x : V) :
    mv (defect 1 B A) x = x - mv B (mv A x) := by
  ext i
  simp only [mv, defect, total_eq, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.mul_sum, mul_assoc, Pi.sub_apply, ite_mul, zero_mul, one_pow, one_mul]
  rw [Finset.sum_ite_eq, Finset.sum_comm (f := fun k j => B i j * (A j k * x k))]
  simp

lemma inc_sum (x y : V) (i j : I) (f : Bool → ℝ) :
    (∑ k : I, inc i.1 j k.1 * f k.2 * (x-y) k) =
      f false * (d x i.1 j false - d y i.1 j false) +
      f true * (d x i.1 j true - d y i.1 j true) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, inc, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Pi.sub_apply, mul_ite, ite_mul, zero_mul, mul_one, one_mul, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, d]
  ring

lemma linear_eq (p : V) (w : P → V) (x y : V) (i j : I) :
    (∑ k : I, inc i.1 j k.1 * coef 1 p w i j k.2 * (x-y) k) =
      linearPart p w x y i j := by
  rw [inc_sum]
  rcases i with ⟨a,u⟩
  cases u <;> simp [coef, linearPart,linSq] <;> ring

lemma jac_action (p : V) (w : P → V) (x y : V) (i : I) :
    mv (jac 1 p w) (x-y) i = penalty i * (x i - y i) - ∑ j, linearPart p w x y i j := by
  simp only [mv, jac, total_eq, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, ite_mul, zero_mul, one_pow, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => linear_eq p w x y i j)

lemma sumB {f : V} {a : ℝ} (h : ∀ i, |f i| ≤ a) : |∑ i, f i| ≤ 14*a := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  simpa [I,P] using Finset.sum_le_card_nsmul Finset.univ (fun i => |f i|) a (fun i _ => h i)

lemma mv_bound {A : Mat ℝ} {M : ℝ} (h : ∀ i j, |A i j| ≤ M) (x : V) :
    ‖mv A x‖ ≤ 14*(M*‖x‖) := by
  have mm := (abs_nonneg _).trans (h (0,false) (0,false))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact sumB fun j => prodB (h i j) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j)

variable {p x y : V} {w : P → V} {b : Mat ℝ}

lemma residualB (g : Good p w b) : ‖F p‖ ≤ 2017 * eps := by
  apply (pi_norm_le_iff_of_nonneg (by unfold eps; positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have h := minusB (g.residual i) (sumB (atCenter g i))
  simp only [res,total_eq,one_pow,mul_one,Finset.sum_sub_distrib] at h
  rw [show F p i = (penalty i * p i - ∑ j, d p i.1 j i.2 * w i.1 j ^ 3) -
      ((∑ j, force p i j) - ∑ j, d p i.1 j i.2 * w i.1 j ^ 3) by unfold F; ring]
  exact h.trans (by linarith)

lemma remB (g : Good p w b) (hx : dist x p ≤ ρ) (hy : dist y p ≤ ρ) :
    ‖F x - F y - mv (jac 1 p w) (x-y)‖ ≤ 14 * (1/10^10 * dist x y) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply, jac_action]
  have h := sumB (edge g hx hy i)
  simp only [Finset.sum_sub_distrib] at h
  rw [show F x i - F y i - (penalty i * (x i - y i) - ∑ j, linearPart p w x y i j) =
      -(((∑ j, force x i j) - ∑ j, force y i j) - ∑ j, linearPart p w x y i j) by
        unfold F; ring, abs_neg]
  exact h

end
end Half
