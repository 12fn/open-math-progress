import rank
namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section
variable {T S D X x : ℕ}

def axis (D X : ℕ) (θ : ℝ) (a r : ℕ) : ℝ := (X:ℝ)^a *
    ∑ t ∈ range (16*D), if a + t = r then term (θ*X) t else 0

theorem axis_nonneg {θ : ℝ} (ht : 0 ≤ θ) (a r : ℕ) : 0 ≤ axis D X θ a r := by
  refine mul_nonneg (by positivity) (sum_nonneg fun t _ => ?_)
  split
  · exact term_pos (by positivity) _
  · exact le_rfl

theorem axis_bound {θ : ℝ} (ht : 0 ≤ θ) (hB : exp (θ*X) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hx : X^T ≤ 2^D) (a : Fin T) (r : ℕ) :
    axis D X θ a.val r ≤ ((2:ℝ)^D)^2 := by
  have h1 : (X:ℝ)^a.val ≤ 2^D := by
    exact_mod_cast (Nat.pow_le_pow_right hX a.isLt.le).trans hx
  unfold axis
  rw [sq]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
    (mul_le_mul_of_nonneg_right h1 (by positivity))
  apply le_trans _ ((trunc_le (by positivity) (16*D)).trans hB)
  apply sum_le_sum
  intro t _
  split
  · exact le_rfl
  · exact term_pos (by positivity) _

theorem axis_eval (D : ℕ) (θ : ℝ) (a : Fin T) (x : ℕ) (hX : 0 < X) :
    (∑ r : Fin (T+16*D), axis D X θ a.val r.val * ((x:ℝ)/X)^r.val) =
      (x:ℝ)^a.val * trunc (θ*x) (16*D) := by
  rw [Fin.sum_univ_eq_sum_range (fun r => axis D X θ a.val r * ((x:ℝ)/X)^r)]
  simp only [axis,trunc,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have hlt : a.val + t ∈ range (T+16*D) := mem_range.mpr
    (Nat.add_lt_add a.isLt (mem_range.mp ht))
  rw [sum_eq_single_of_mem (a.val+t) hlt]
  · simp only [if_true,term,pow_add,div_pow,mul_pow]
    have hx : (X:ℝ) ≠ 0 := by positivity
    field_simp
  intro b _ hb
  simp [Ne.symm hb]

def Good (D y s : ℕ) (r : ℝ) : Prop :=
  ((2:ℝ)^D)^16 * |exp r - (y:ℝ)^s| ≤ exp r

theorem approx_tail {u : ℝ} (hu : 0 ≤ u) (h : exp u ≤ (2:ℝ)^D) :
    ((2:ℝ)^D)^16 * (exp u - trunc u (16*D)) ≤ ((2:ℝ)^D)^2 := by
  have ht := tail_bound hu (16*D)
  rw [mul_comm 16 D,pow_mul,mul_comm D 16] at ht
  exact ht.trans (pow_le_pow_left₀ (exp_pos _).le h 2)

theorem approx_two {u v t m : ℝ} {y s : ℕ} (hd : 0 < D) (hu : 0 ≤ u)
    (hU : exp u ≤ (2:ℝ)^D) (hV : exp v ≤ (2:ℝ)^D) (ht : 0 ≤ t) (ht' : t ≤ exp v)
    (hT : ((2:ℝ)^D)^16 * (exp v - t) ≤ ((2:ℝ)^D)^2)
    (hm : 0 ≤ m) (hm' : m ≤ ((2:ℝ)^D)^2) (hg : Good D y s (u+v)) :
    ((2:ℝ)^D)^5 * |m*(y:ℝ)^s - m*(trunc u (16*D)*t)| ≤ 1 := by
  let B := (2:ℝ)^D
  have hb : 2 ≤ B := by unfold B; exact_mod_cast (Nat.le_self_pow hd.ne' 2)
  have h1 : 1 ≤ B := by linarith only [hb]
  have h2 := trunc_le hu (16*D)
  have h3 := approx_tail hu hU
  unfold Good at hg
  rw [Real.exp_add] at hg
  have ht0 : 0 ≤ trunc u (16*D) := sum_nonneg fun j _ => term_pos hu _
  have h4 := mul_le_mul h2 ht' ht (exp_pos _).le
  have h5 : B^16 * (exp u * exp v - trunc u (16*D)*t) ≤ B^4 := by
    have ha := mul_le_mul h3 hV (exp_pos _).le (by positivity)
    have hb' := mul_le_mul hT (h2.trans hU) ht0 (by positivity)
    apply le_trans _ (show 2*B^3 ≤ B^4 by
      exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ B^3)).trans_eq (by ring))
    unfold B
    linarith only [ha,hb']
  have h6 : B^16 * |(y:ℝ)^s-trunc u (16*D)*t| ≤ B^5 := by
    have ha := hg.trans (mul_le_mul hU hV (exp_pos _).le (by positivity))
    rw [abs_sub_comm] at ha
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (exp u*exp v) _) (by positivity)).trans ?_
    rw [mul_add,abs_of_nonneg (sub_nonneg.mpr h4)]
    apply (add_le_add ha h5).trans
    have he : B*B ≤ B^4 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by decide)
    linarith only [he,mul_le_mul_of_nonneg_right hb (show 0 ≤ B^4 by positivity)]
  rw [← mul_sub,abs_mul,abs_of_nonneg hm,mul_left_comm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^11)
  rw [mul_left_comm,← mul_assoc (B^11),mul_one]
  change m * (B^11*B^5*_) ≤ B^11
  rw [← pow_add]
  apply (mul_le_mul hm' h6 (by positivity) (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ h1 (by decide)

theorem unit_pow (r : ℕ) (hX : 0 < X) (hx : x ≤ X) : ((x:ℝ)/X)^r ≤ 1 :=
  pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hx))

theorem power_cap {a : ℕ} (ha : a ≤ T) (hX : 0 < X) (hx : x ≤ X) (ht : X^T ≤ 2^D) :
    (x:ℝ)^a ≤ 2^D := by
  exact_mod_cast (Nat.pow_le_pow_left hx _).trans ((Nat.pow_le_pow_right hX ha).trans ht)

theorem line_vanish (θ γ : Fin S → ℝ) (ht : ∀ s, 0 ≤ θ s)
    (hU : ∀ s, exp (θ s*X) ≤ (2:ℝ)^D) (hV : ∀ s, exp (γ s) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hT : X^T ≤ 2^D) (hd : 0 < D)
    (hc : S*T ≤ 2^D) (hm : 12*(T+16*D) < S*T) :
    ∃ c : Fin S × Fin T → ℤ, c ≠ 0 ∧ ∀ x y : ℕ, x ≤ X →
      (∀ s, Good D y s.val (θ s*x+γ s)) →
      ∑ s : Fin S, (∑ a : Fin T, (c (s,a):ℚ)*(x:ℚ)^a.val) * (y:ℚ)^s.val = 0 := by
  let W (i : Fin S × Fin T) (r : Fin (T+16*D)) :=
    axis D X (θ i.1) i.2.val r.val * exp (γ i.1)
  have hb : 1 ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
  have hw (i r) : W i r ≤ ((2:ℝ)^D)^6 := by
    apply (mul_le_mul (axis_bound (ht _) (hU _) hX hT i.2 r.val)
      (hV i.1) (exp_pos _).le (by positivity)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ hb (by decide)
  obtain ⟨c,hn,he⟩ := rank_drop
    (fun i r => mul_nonneg (axis_nonneg (ht _) _ _) (exp_pos _).le) hw
    (by simpa using hc) hd (by simpa using hm)
  refine ⟨c,hn,?_⟩
  intro x y hx hg
  have e := he (fun i => x^i.2.val*y^i.1.val) (fun r => ((x:ℝ)/X)^r.val)
    (by intros; positivity) (fun r => unit_pow _ hX hx) (by
      intro i
      have hU' := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (x:ℝ) ≤ X by exact_mod_cast hx) (ht i.1))).trans (hU i.1)
      have h := approx_two hd (mul_nonneg (ht i.1) (Nat.cast_nonneg _)) hU' (hV i.1)
        (exp_pos _).le le_rfl (by simp) (pow_nonneg (Nat.cast_nonneg x) i.2.val)
        ((power_cap i.2.isLt.le hX hx hT).trans (le_self_pow₀ hb (by decide))) (hg i.1)
      push_cast
      simp only [mul_right_comm _ (exp (γ i.1)) _, ← sum_mul, axis_eval D _ _ _ hX]
      rw [mul_assoc ((x:ℝ)^i.2.val)]
      exact h)
  simp only [Fintype.sum_prod_type,Int.natCast_mul,Int.natCast_pow,← mul_assoc,← sum_mul] at e
  exact_mod_cast e

theorem plane_vanish {Z : ℕ} (θ μ : Fin S → ℝ) (ht : ∀ s, 0 ≤ θ s) (hu : ∀ s, 0 ≤ μ s)
    (hU : ∀ s, exp (θ s*X) ≤ (2:ℝ)^D) (hV : ∀ s, exp (μ s*Z) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hT : X^T ≤ 2^D) (hZ : 0 < Z) (hT' : Z^T ≤ 2^D) (hd : 0 < D)
    (hc : S*(T*T) ≤ 2^D) (hm : 12*((T+16*D)*(T+16*D)) < S*(T*T)) :
    ∃ c : Fin S → ZeroGrid.Coef T T, c ≠ 0 ∧ ∀ x z y : ℕ, x ≤ X → z ≤ Z →
      (∀ s, Good D y s.val (θ s*x+μ s*z)) →
      ∑ s : Fin S, ZeroGrid.polyVal (c s) x z * (y:ℤ)^s.val = 0 := by
  let W (i : Fin S × Fin T × Fin T) (r : Fin (T+16*D) × Fin (T+16*D)) :=
    axis D X (θ i.1) i.2.1.val r.1.val * axis D Z (μ i.1) i.2.2.val r.2.val
  have hb : 1 ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
  have hw (i r) : W i r ≤ ((2:ℝ)^D)^6 := by
    apply (mul_le_mul (axis_bound (ht _) (hU _) hX hT i.2.1 r.1.val)
      (axis_bound (hu _) (hV _) hZ hT' i.2.2 r.2.val)
      (axis_nonneg (hu _) _ _) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ hb (by decide)
  obtain ⟨c,hn,he⟩ := rank_drop
    (fun i r => mul_nonneg (axis_nonneg (ht _) _ _) (axis_nonneg (hu _) _ _)) hw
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
      have h := approx_two hd (mul_nonneg (ht i.1) (Nat.cast_nonneg _)) hU' hV'
        (sum_nonneg fun j _ => term_pos hv' j) (trunc_le hv' _) (approx_tail hv' hV')
        (by positivity) (show (x:ℝ)^i.2.1.val * (z:ℝ)^i.2.2.val ≤ ((2:ℝ)^D)^2 from by
          rw [sq]
          exact mul_le_mul (power_cap i.2.1.isLt.le hX hx hT)
            (power_cap i.2.2.isLt.le hZ hz hT') (by positivity) (by positivity)) (hg i.1)
      push_cast
      rw [Fintype.sum_prod_type]
      simp only [mul_mul_mul_comm (axis D X _ _ _) (axis D Z _ _ _) _ _, ← mul_sum,
        ← sum_mul, axis_eval D _ _ _ hX, axis_eval D _ _ _ hZ]
      rw [mul_mul_mul_comm ((x:ℝ)^i.2.1.val) (trunc _ _) _ _]
      exact h)
  rw [Fintype.sum_prod_type] at e
  simp only [ZeroGrid.polyVal,Int.natCast_mul,Int.natCast_pow,mul_assoc,sum_mul] at e ⊢
  exact e

end
end PrimeCollision.RealGrid
