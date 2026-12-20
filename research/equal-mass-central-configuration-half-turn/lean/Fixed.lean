import Linear

/-! Invertibility from the matrix defect bound and the contraction on the closed box. -/
namespace Half
noncomputable section

lemma inject {A B : Mat ℝ}
    (h : ∀ i k, |defect 1 B A i k| ≤ 1/10^6) : Function.Injective (mv B) := by
  let C : V →ₗ[ℝ] V :=
    { toFun := fun x => mv B (mv A x)
      map_add' := by
        intro x y
        ext i
        simp [mv,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext i
        simp [mv, Finset.mul_sum, mul_left_comm] }
  have inj : Function.Injective C := by
    intro x y he
    change mv B (mv A x) = mv B (mv A y) at he
    have hi := mv_bound h (x-y)
    rw [mv_defect, mv_sub A, mv_sub B, he, sub_self, sub_zero] at hi
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))
  have surj : Function.Surjective (mv B) := fun z => by
    obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp inj z
    exact ⟨mv A x,hx⟩
  let L : V →ₗ[ℝ] V :=
    { toFun := mv B
      map_add' := by
        intro x y
        ext i
        simp [mv,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext i
        simp [mv, Finset.mul_sum, mul_left_comm] }
  exact (LinearMap.injective_iff_surjective (f := L)).mpr surj

def step (b : Mat ℝ) (x : V) := x - mv b (F x)

variable {p x y : V} {w : P → V} {b : Mat ℝ}

lemma step_dist (g : Good p w b) (hx : dist x p ≤ ρ) (hy : dist y p ≤ ρ) :
    dist (step b x) (step b y) ≤ 1/2 * dist x y := by
  rw [dist_eq_norm, show step b x - step b y =
       mv (defect 1 b (jac 1 p w)) (x-y) -
         mv b (F x - F y - mv (jac 1 p w) (x-y)) by
    rw [mv_defect, mv_sub b (F x - F y), mv_sub b (F x)]
    unfold step
    abel]
  apply (norm_sub_le ..).trans
  apply (add_le_add (mv_bound g.approx _) (mv_bound g.matrix _)).trans
  rw [← dist_eq_norm]
  linarith [remB g hx hy, dist_nonneg (x:=x) (y:=y)]

theorem solve (g : Good p w b) : ∃ x : V, dist x p ≤ ρ ∧ F x = 0 := by
  have hp : p ∈ Metric.closedBall p ρ := Metric.mem_closedBall_self (by unfold ρ; positivity)
  have move : dist (step b p) p ≤ ρ/2 := by
    rw [dist_eq_norm, step, sub_right_comm, sub_self, zero_sub, norm_neg]
    apply (mv_bound g.matrix _).trans
    have h := residualB g
    unfold ρ
    unfold eps at h
    linarith
  have maps : Set.MapsTo (step b) (Metric.closedBall p ρ) (Metric.closedBall p ρ) := by
    intro x hx
    rw [Metric.mem_closedBall] at hx ⊢
    apply (dist_triangle _ (step b p) _).trans
    linarith [step_dist g hx (Metric.mem_closedBall.mp hp)]
  have contract : ContractingWith (1/2) (Set.MapsTo.restrict (step b) _ _ maps) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact
      step_dist g (Metric.mem_closedBall.mp x.property) (Metric.mem_closedBall.mp y.property)
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete maps contract hp (edist_ne_top _ _)
  refine ⟨x,hx,inject g.approx ?_⟩
  change x - mv b (F x) = x at hfix
  rw [sub_eq_self.mp hfix]
  ext i
  simp [mv]

end
end Half
