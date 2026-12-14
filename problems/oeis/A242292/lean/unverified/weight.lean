import twoOdd
namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section
variable {T S D X : ℕ}
theorem approx_weight {u v t m r : ℝ} {y s : ℕ} (hd : 0 < D) (hu : 0 ≤ u)
    (hU : exp u ≤ (2:ℝ)^D) (hV : exp v ≤ (2:ℝ)^D) (ht : 0 ≤ t) (ht' : t ≤ exp v)
    (hT : ((2:ℝ)^D)^16 * (exp v - t) ≤ ((2:ℝ)^D)^2)
    (hm : 0 ≤ m) (hm' : m ≤ ((2:ℝ)^D)^2) (hr : exp r ≤ (2:ℝ)^D) (hg : Good D y s (r+(u+v))) :
    ((2:ℝ)^D)^5 * |m*(y:ℝ)^s - m*(exp r*(trunc u (16*D)*t))| ≤ 1 := by
  let B := (2:ℝ)^D
  have hb : 2 ≤ B := by unfold B; exact_mod_cast (Nat.le_self_pow hd.ne' 2)
  have h1 : 1 ≤ B := by linarith only [hb]
  have h2 := trunc_le hu (16*D)
  have h3 := approx_tail hu hU
  unfold Good at hg
  rw [Real.exp_add,Real.exp_add] at hg
  have ht0 : 0 ≤ trunc u (16*D) := sum_nonneg fun j _ => term_pos hu _
  have h4 := mul_le_mul h2 ht' ht (exp_pos _).le
  have h5 : B^16 * (exp u * exp v - trunc u (16*D)*t) ≤ B^4 := by
    have ha := mul_le_mul h3 hV (exp_pos _).le (by positivity)
    have hb' := mul_le_mul hT (h2.trans hU) ht0 (by positivity)
    apply le_trans _ (show 2*B^3 ≤ B^4 by
      exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ B^3)).trans_eq (by ring))
    unfold B
    linarith only [ha,hb']
  have h6 : B^16 * |(y:ℝ)^s-exp r*(trunc u (16*D)*t)| ≤ B^6 := by
    have ha := hg.trans (mul_le_mul hr (mul_le_mul hU hV (exp_pos _).le (by positivity))
      (by positivity) (by positivity))
    rw [abs_sub_comm] at ha
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (exp r*(exp u*exp v)) _) (by positivity)).trans ?_
    rw [mul_add,abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h4 (exp_pos r).le)),
      ← mul_sub,mul_left_comm (B^16) (exp r)]
    apply (add_le_add ha (mul_le_mul hr h5 (by positivity) (by positivity))).trans
    have he : B^3 ≤ B^5 := pow_le_pow_right₀ h1 (by decide)
    change B*(B*B)+B*B^4 ≤ B^6
    linarith only [he,mul_le_mul_of_nonneg_right hb (show 0 ≤ B^5 by positivity)]
  rw [← mul_sub,abs_mul,abs_of_nonneg hm,mul_left_comm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^11)
  rw [mul_left_comm,← mul_assoc (B^11),mul_one]
  change m * (B^11*B^5*_) ≤ B^11
  rw [← pow_add]
  apply (mul_le_mul hm' h6 (by positivity) (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ h1 (by decide)

theorem weighted_vanish {Z : ℕ} (θ μ γ : Fin S → ℝ)
    (hG : ∀ s, exp (γ s) ≤ (2:ℝ)^D) (ht : ∀ s, 0 ≤ θ s) (hu : ∀ s, 0 ≤ μ s)
    (hU : ∀ s, exp (θ s*X) ≤ (2:ℝ)^D) (hV : ∀ s, exp (μ s*Z) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hT : X^T ≤ 2^D) (hZ : 0 < Z) (hT' : Z^T ≤ 2^D) (hd : 0 < D)
    (hc : S*(T*T) ≤ 2^D) (hm : 12*((T+16*D)*(T+16*D)) < S*(T*T)) :
    ∃ c : Fin S → ZeroGrid.Coef T T, c ≠ 0 ∧ ∀ x z y : ℕ, x ≤ X → z ≤ Z →
      (∀ s, Good D y s.val (γ s+(θ s*x+μ s*z))) →
      ∑ s : Fin S, ZeroGrid.polyVal (c s) x z * (y:ℤ)^s.val = 0 := by
  let W (i : Fin S × Fin T × Fin T) (r : Fin (T+16*D) × Fin (T+16*D)) :=
    exp (γ i.1) * (axis D X (θ i.1) i.2.1.val r.1.val * axis D Z (μ i.1) i.2.2.val r.2.val)
  have hb : 1 ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
  have hw (i r) : W i r ≤ ((2:ℝ)^D)^6 := by
    apply (mul_le_mul (hG i.1) (mul_le_mul (axis_bound (ht _) (hU _) hX hT i.2.1 r.1.val)
      (axis_bound (hu _) (hV _) hZ hT' i.2.2 r.2.val)
      (axis_nonneg (hu _) _ _) (by positivity))
      (mul_nonneg (axis_nonneg (ht _) _ _) (axis_nonneg (hu _) _ _)) (by positivity)).trans
    rw [← pow_add,← pow_succ']
    exact pow_le_pow_right₀ hb (by decide)
  obtain ⟨c,hn,he⟩ := rank_drop
    (fun i r => mul_nonneg (exp_pos _).le (mul_nonneg (axis_nonneg (ht _) _ _) (axis_nonneg (hu _) _ _))) hw
    (by simpa using hc) hd (by simpa using hm)
  refine ⟨fun s j => c (s,j),fun h => hn (funext fun i => congrFun (congrFun h i.1) i.2),?_⟩
  intro x z y hx hz hg
  have e := he (fun i => x^i.2.1.val*z^i.2.2.val*y^i.1.val)
    (fun r => ((x:ℝ)/X)^r.1.val * ((z:ℝ)/Z)^r.2.val)
    (by intros; positivity) (fun r => mul_le_one₀ (unit_pow _ hX hx) (by positivity) (unit_pow _ hZ hz)) (by
      intro i
      have hU' := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (x:ℝ) ≤ X by exact_mod_cast hx) (ht i.1))).trans (hU i.1)
      have hV' := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (z:ℝ) ≤ Z by exact_mod_cast hz) (hu i.1))).trans (hV i.1)
      have hv' := mul_nonneg (hu i.1) (Nat.cast_nonneg z)
      have h := approx_weight hd (mul_nonneg (ht i.1) (Nat.cast_nonneg _)) hU' hV'
        (sum_nonneg fun j _ => term_pos hv' j) (trunc_le hv' _) (approx_tail hv' hV')
        (by positivity) (show (x:ℝ)^i.2.1.val * (z:ℝ)^i.2.2.val ≤ ((2:ℝ)^D)^2 from by
          rw [sq]
          exact mul_le_mul (power_cap i.2.1.isLt.le hX hx hT)
            (power_cap i.2.2.isLt.le hZ hz hT') (by positivity) (by positivity)) (hG i.1) (hg i.1)
      push_cast
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc (exp (γ i.1)),mul_mul_mul_comm (axis D X _ _ _) (axis D Z _ _ _) _ _, ← mul_sum,
        ← sum_mul, axis_eval D _ _ _ hX, axis_eval D _ _ _ hZ]
      rw [mul_mul_mul_comm ((x:ℝ)^i.2.1.val) (trunc _ _) _ _]
      rw [mul_left_comm (exp (γ i.1))]; exact h)
  rw [Fintype.sum_prod_type] at e
  simp only [ZeroGrid.polyVal,Int.natCast_mul,Int.natCast_pow,mul_assoc,sum_mul] at e ⊢
  exact e

end
end PrimeCollision.RealGrid
