import DResults
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.RationalTest

section
variable {F : Type} [Field F]

def lowerE (x : F) (k : ℕ) := (1+(-x)/k)^k
def upperE (x : F) (k : ℕ) := ((1+x/k)^k)⁻¹
def errorAt (F : Type) [Field F] (n : ℕ) : F := 2*(1/2)^n

def B (t z w : F) (n : ℕ) :=
  ∑ j ∈ range (20+n),
    let a := (j:F)+1
    (4*t^2*a^6+3*a^2)*z^((j+1)^2) - 12*t*a^4*w^((j+1)^2)

def C (u l v z w : F) (n : ℕ) :=
  ∑ j ∈ range (20+n),
    let a := (j:F)+1
    (7/2*a^2+(15*v+5/2)*a^4+81/2*u^2*a^6+(4*v+10)*u^2*a^8+2/3*u^4*a^10)*
      z^((j+1)^2) -
    (73/2*l*a^4+(20*v+15)*l*a^6+32/3*l^3*a^8+4/3*l^3*a^10)*w^((j+1)^2)
end

noncomputable section

lemma exp_pair {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) {k : ℕ} (hk : 4 ≤ k) :
    0 ≤ lowerE x k ∧ lowerE x k ≤ exp (-x) ∧ exp (-x) ≤ upperE x k := by
  have hp : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0:ℝ) < k := by linarith
  have ha : 0 ≤ 1+(-x)/(k:ℝ) := by
    have hb : -(1:ℝ) ≤ (-x)/k := by rw [le_div_iff₀ hk']; linarith
    linarith
  refine ⟨pow_nonneg ha _,?_,?_⟩
  · unfold lowerE
    refine le_trans (pow_le_pow_left₀ ha ((add_comm _ _).le.trans (add_one_le_exp _)) k) ?_
    rw [← exp_nat_mul,mul_div_cancel₀ _ hk'.ne']
  · have hx : 0 < x := by linarith
    rw [upperE,exp_neg,inv_le_inv₀ (exp_pos _) (by positivity)]
    refine le_trans (pow_le_pow_left₀ (by positivity : 0 ≤ 1+x/(k:ℝ))
      ((add_comm _ _).le.trans (add_one_le_exp _)) k) ?_
    rw [← exp_nat_mul,mul_div_cancel₀ _ hk'.ne']

lemma lower_lim (x : ℝ) : Tendsto (lowerE x) atTop (𝓝 (exp (-x))) :=
  tendsto_one_add_div_pow_exp _

lemma upper_lim (x : ℝ) : Tendsto (upperE x) atTop (𝓝 (exp (-x))) := by
  rw [exp_neg]
  exact (tendsto_one_add_div_pow_exp x).inv₀ (exp_pos x).ne'

lemma error_lim : Tendsto (errorAt ℝ) atTop (𝓝 0) := by
  unfold errorAt
  simpa [errorAt] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul 2

lemma bmono {x z z' w w' : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : B x z w n ≤ B x z' w' n := by
  unfold B
  apply sum_le_sum
  intro j _
  dsimp only
  gcongr

lemma cmono {u l u' l' v z z' w w' : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l') (hv : 0 ≤ v)
    (hu' : u ≤ u') (hl' : l' ≤ l) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : C u l v z w n ≤ C u' l' v z' w' n := by
  have hl0 := hl.trans hl'
  unfold C
  apply sum_le_sum
  intro j _
  dsimp only
  gcongr

lemma bcont {T : Type} [TopologicalSpace T] {x z w : T → ℝ}
    (hx : Continuous x) (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => B (x t) (z t) (w t) n) := by
  unfold B
  fun_prop

lemma ccont {T : Type} [TopologicalSpace T] {u l v z w : T → ℝ}
    (hu : Continuous u) (hl : Continuous l) (hv : Continuous v)
    (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => C (u t) (l t) (v t) (z t) (w t) n) := by
  unfold C
  fun_prop

lemma bfull (x : ℝ) (n : ℕ) :
    B x (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), baseTerm x (j+1) := by
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [← exp_nat_mul,baseTerm,leading,pol]
  push_cast
  rw [show ((j:ℝ)+1)^2*(-x) = -(((j:ℝ)+1)^2*x) by ring]
  ring

lemma cfull (x v : ℝ) (n : ℕ) :
    C x x v (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), correctionTest x v (j+1) := by
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [← exp_nat_mul,test_eq,polyTest]
  push_cast
  rw [show ((j:ℝ)+1)^2*(-x) = -(((j:ℝ)+1)^2*x) by ring]
  ring

def base (x : ℝ) := -deriv heightDensity (√x)
def correction (x v : ℝ) := (-curvature x)*(shiftQ x-v)

lemma bsum {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm x (j+1)) (base x) := by
  have h := base_general (sqrt_pos_of_pos hx)
  rw [sq_sqrt hx.le] at h
  exact h

lemma csum {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) (v : ℝ) :
    HasSum (fun j : ℕ => correctionTest x v (j+1)) (correction x v) := by
  have hx : 0 < x := by linarith
  have hc := (curvature_neg (show 2 ≤ x by linarith) (by linarith)).ne
  unfold correction
  rw [show -curvature x*(shiftQ x-v) = (5*x/2-v)*(-curvature x)-bias x by
    unfold shiftQ; field_simp; ring]
  exact ((slope_sum hx).mul_left (5*x/2-v)).sub (bias_sum hx)

lemma tail_est {x w : ℝ} {f : ℝ → ℝ} (hx : 8/3 ≤ x)
    (hs : HasSum (fun j : ℕ => f (j+1)) w)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*x)))) (n : ℕ) :
    |w - ∑ j ∈ range (20+n), f ((j:ℝ)+1)| ≤ errorAt ℝ n := by
  have ht : HasSum (fun j : ℕ => f (((j+(20+n):ℕ):ℝ)+1))
      (w-∑ i ∈ range (20+n), f ((i:ℝ)+1)) := by
    rw [hasSum_nat_add_iff (f := fun j : ℕ => f ((j:ℝ)+1)),sub_add_cancel]
    exact hs
  have he : HasSum (fun j : ℕ => (1/2:ℝ)^n * (1/2:ℝ)^j) (errorAt ℝ n) := by
    convert! (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
      (by norm_num)).mul_left ((1/2:ℝ)^n) using 1
    unfold errorAt
    ring
  have ha (j : ℕ) : |f (((j+(20+n):ℕ):ℝ)+1)| ≤ (1/2:ℝ)^n * (1/2:ℝ)^j := by
    rw [← pow_add, show ((j+(20+n):ℕ):ℝ)+1 = ((n+j:ℕ):ℝ)+21 by push_cast; ring]
    refine (hb _ (by simp; positivity)).trans ((Lattice.far_terms hx (n+j)).trans ?_)
    have hS : (1:ℝ) ≤ Bounds.S := by norm_num [Bounds.S]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one Bounds.S_pos).mpr hS)
  exact abs_le.mpr ⟨hasSum_le (fun j => (abs_le.mp (ha j)).1) he.neg ht,
    hasSum_le (fun j => (abs_le.mp (ha j)).2) ht he⟩

lemma best {x : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (n : ℕ) :
    |base x - B x (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n := by
  rw [bfull]
  apply tail_est hx (bsum (by linarith : 0 < x)) _ n
  intro a ha
  have ha' : 1 ≤ a := by linarith
  have hu' := pow_le_pow_right₀ ha' (by decide : 6 ≤ 10)
  have hv := pow_le_pow_right₀ ha' (by decide : 4 ≤ 10)
  have hw := pow_le_pow_right₀ ha' (by decide : 2 ≤ 10)
  rw [baseTerm, leading, mul_comm (exp _), ← mul_assoc, abs_mul, abs_of_pos (exp_pos _),
    ← mul_assoc 1000]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have h₁ : a^2*x ≤ 3*a^2 := by nlinarith
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ : 0 ≤ a^2*x := by positivity
  rw [pol, abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg a), mul_nonneg (sq_nonneg a) h₃,
    mul_nonneg (sq_nonneg a) (sq_nonneg (a^2*x)), pow_nonneg (show 0 ≤ a by linarith) 4]

lemma cest {x v : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (hv : 3 ≤ v) (hv' : v ≤ 4) (n : ℕ) :
    |correction x v - C x x v (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n := by
  rw [cfull]
  apply tail_est hx (csum hx hu v) _ n
  intro a ha
  rw [test_eq, abs_mul, abs_of_pos (exp_pos _), ← mul_assoc 1000]
  exact mul_le_mul_of_nonneg_right (poly_bound hx hu hv hv' (by linarith : 3 ≤ a)) (exp_pos _).le

lemma base_sign {K x : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : 8/3 ≤ x) (hu : x ≤ 11/4) :
    (base x < 0 ↔ x < K^2) ∧ (0 < base x ↔ K^2 < x) := by
  have hx : √x ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by linarith),sqrt_le_sqrt (by linarith)⟩
  have hh := scale_range hk hm
  have he := (hm.isLocalMax (Ioi_mem_nhds hk)).deriv_eq_zero
  unfold base
  rw [neg_lt_zero,neg_pos,← sqrt_lt' hk, ← lt_sqrt hk.le]
  constructor
  · rw [← he]
    exact slope_strict.lt_iff_gt hh hx
  · rw [← he]
    exact slope_strict.lt_iff_gt hx hh
end
end HeightSwitch.RationalTest
