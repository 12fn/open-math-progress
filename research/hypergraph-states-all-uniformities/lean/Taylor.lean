import Mathlib

/-! Directional Taylor bound on the squared norm of a complex analytic numerator.
Only pointwise derivatives and bounds on a closed disk are required. -/
noncomputable section
namespace HyperPeak
open Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 700000

private lemma increasing {f g : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    f 0 ≤ f x := by
  have hm : MonotoneOn f (Icc (0:ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc 0 1)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hg t (interior_subset ht))
  exact hm (left_mem_Icc.mpr zero_le_one) hx hx.1

private lemma lower {f g h : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Icc (0:ℝ) 1, -(2*c) ≤ h t) :
    f 0 + g 0 - c ≤ f 1 := by
  have ha : ∀ t ∈ Icc (0:ℝ) 1, g 0 ≤ g t + 2*c*t := by
    intro t ht
    have hi := increasing (f := fun u => g u + 2*c*u) (g := fun u => h u + 2*c*1)
      (fun u hu => (hg u hu).add ((hasDerivAt_id' u).const_mul (2*c)))
      (fun u hu => by linarith [hh u hu]) t ht
    simpa using hi
  have hb := increasing (f := fun u => f u - g 0*u + c*(u*u))
    (g := fun u => g u - g 0 * 1 + c * (1*u+u*1))
    (fun u hu => by
      have hd := hasDerivAt_id' u
      exact ((hf u hu).sub (hd.const_mul (g 0))).add ((hd.mul hd).const_mul c))
    (fun u hu => by linarith [ha u hu]) 1 (right_mem_Icc.mpr zero_le_one)
  linarith

private lemma secondBound {f g h : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Icc (0:ℝ) 1, |h t| ≤ 2*c) :
    |f 1 - f 0 - g 0| ≤ c := by
  have hl := lower hf hg (fun t ht => (abs_le.mp (hh t ht)).1)
  have hu := lower (f := fun t => -f t) (g := fun t => -g t) (h := fun t => -h t)
    (c := c) (fun t ht => (hf t ht).neg) (fun t ht => (hg t ht).neg)
    (fun t ht => neg_le_neg (abs_le.mp (hh t ht)).2)
  rw [abs_le]
  constructor <;> linarith

/-- Bound the Taylor error on a segment from 0 to z using a bound on
the sum of the two terms in half of the second directional derivative. -/
theorem diskTaylor {P Q W : ℂ → ℂ} {z : ℂ} {R K : ℝ}
    (hP : ∀ w : ℂ, ‖w‖ ≤ R → HasDerivAt P (Q w) w)
    (hQ : ∀ w : ℂ, ‖w‖ ≤ R → HasDerivAt Q (W w) w)
    (hb : ∀ w : ℂ, ‖w‖ ≤ R → ‖P w‖ * ‖W w‖ + ‖Q w‖ ^ 2 ≤ K)
    (hz : ‖z‖ ≤ R) :
    |‖P z‖^2 - ‖P 0‖^2 - 2*⟪P 0, Q 0*z⟫| ≤ K*‖z‖^2 := by
  let w (t : ℝ) := (t : ℂ)*z
  have hw (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖w t‖ ≤ R := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
  have hd (t : ℝ) : HasDerivAt w z t := by
    simpa [w] using (((hasDerivAt_id' (t:ℂ)).mul_const z).comp_ofReal (z := t))
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => P (w s)) (Q (w t)*z) t :=
    (hP _ (hw t ht)).comp t (hd t)
  have hq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => Q (w s)*z) (W (w t)*z*z) t :=
    ((hQ _ (hw t ht)).comp t (hd t)).mul_const z
  have h := secondBound (f := fun t => ‖P (w t)‖^2)
    (g := fun t => 2*⟪P (w t), Q (w t)*z⟫)
    (h := fun t => 2*(⟪P (w t), W (w t)*z*z⟫ + ⟪Q (w t)*z, Q (w t)*z⟫))
    (c := K*‖z‖^2) (fun t ht => (hp t ht).norm_sq)
    (fun t ht => ((hp t ht).inner ℝ (hq t ht)).const_mul 2)
    (fun t ht => by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm ..)
        (abs_real_inner_le_norm ..)).trans ?_)
      simp only [norm_mul]
      convert (mul_le_mul_of_nonneg_right (hb _ (hw t ht)) (sq_nonneg ‖z‖)) using 1
      ring)
  simpa [w] using h

end HyperPeak
