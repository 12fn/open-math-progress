import OMAStatements.S_oeis_a259899

-- Credit: @MBimrose

/-!
# Reduction oeis-a259899.R2: splitting the maximizer from the floor law

The statement's `main` asks for a single real `K` that is (a) a maximizer of the
height density `heightDensity` on the positive reals and (b) the slope constant of a
floor law for the modal height of every row.

These two properties are of a completely different nature and are proved by different
mathematics, so this reduction isolates them:

* `H1` is analytic: it concerns only the smooth function `heightDensity` and asserts
  that its maximum on `(0, ∞)` is attained. Nothing about Dyck paths enters. (The proof reduces to the small-`x` bound
  `|heightDensity x| ≤ 1/12` on `(0, 1/2]`: the function is continuous on that
  interval, is bounded by `1/12` from `x ≥ 20` on, and `1/12 ≤ heightDensity (3/2)`,
  so a maximum is attained once the bound near `0` is known.)
* `H2` is arithmetic: given any such maximizer `K` (they need not be unique, so the
  hypothesis is quantified over all of them) it asserts the existence of constants
  `q : ℝ` and `r : ℝ`, fixed once and for all, such that for every `n ≥ 1` the
  integer `modalHeight n` is the floor of `√(K²n + q) + r`, with `K²n + q ≥ 0`.
  This is the whole arithmetic difficulty of A259899, and it is stated here for
  an arbitrary maximizer, so it is not the target in disguise.

`main` reassembles the two: pick the maximizer given by `H1`, and apply `H2` to it.
-/

namespace OMA.R_oeis_a259899_R2

open OMA.S_oeis_a259899

/-- Step H1 (analysis): the height density attains its maximum on the positive reals. -/
def H1 : Prop :=
  ∃ K : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi (0 : ℝ)) K

/-- Step H2 (arithmetic): every maximizer `K` is the slope constant of the floor law,
with constants `q` and `r` independent of `n`. -/
def H2 : Prop :=
  ∀ K : ℝ, K ∈ Set.Ioi (0 : ℝ) → IsMaxOn heightDensity (Set.Ioi (0 : ℝ)) K →
    ∃ q r : ℝ, ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259899.main := by
  rintro ⟨K, hK, hmax⟩ h2
  obtain ⟨q, r, hqr⟩ := h2 K hK hmax
  exact ⟨K, q, r, hK, hmax, hqr⟩

end OMA.R_oeis_a259899_R2

open OMA.S_oeis_a259899 Real Filter Topology

namespace HeightDensityMax

noncomputable section

/- The Gaussian moments and their derivatives on the positive half-line. -/

def term (k n : ℕ) (u : ℝ) : ℝ :=
  ((n : ℝ)+1)^(2*k) * exp (-u*((n : ℝ)+1)^2)

def G (k : ℕ) (u : ℝ) := ∑' n : ℕ, term k n u

lemma term_sum (k : ℕ) {u : ℝ} (hu : 0 < u) : Summable (fun n => term k n u) := by
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_exp_neg_nat_mul (2*k) hu)
  apply Summable.of_nonneg_of_le _ _ h
  · intro n; unfold term; positivity
  · intro n
    unfold term
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
#print axioms term_sum

lemma term_deriv (k n : ℕ) (u : ℝ) :
    HasDerivAt (term k n) (-term (k+1) n u) u := by
  unfold term
  convert! (((hasDerivAt_id' u).neg.mul_const (((n : ℝ)+1)^2)).exp.const_mul
    (((n : ℝ)+1)^(2*k))) using 1
  rw [Nat.mul_add, pow_add]
  dsimp
  ring
#print axioms term_deriv

lemma G_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G k) (-G (k+1) u) u := by
  have hu' : u ∈ Set.Ioi (u/2) := by simp; linarith
  unfold G
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected (g := term k)
    (g' := fun n x => -term (k+1) n x) (term_sum (k+1) (half_pos hu))
    isOpen_Ioi isPreconnected_Ioi (fun n x _ => term_deriv k n x) ?_ hu'
    (term_sum k hu) hu'
  intro n x hx
  rw [norm_neg, Real.norm_of_nonneg (show 0 ≤ term (k+1) n x by unfold term; positivity)]
  unfold term
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hx)) (sq_nonneg _)
#print axioms G_deriv

/- Poisson summation for the even Gaussian. -/

lemma theta_int {u : ℝ} (hu : 0 < u) :
    ∑' n : ℤ, exp (-u*(n : ℝ)^2) = 1 + 2 * G 0 u := by
  have h : HasSum (fun n : ℕ => exp (-u*((n : ℝ)+1)^2)) (G 0 u) := by
    simpa only [G, term, mul_zero, pow_zero, one_mul] using (term_sum 0 hu).hasSum
  have h' : HasSum (fun n : ℕ => exp (-u*(n : ℝ)^2)) (G 0 u + 1) := by
    have he := (hasSum_nat_add_iff (f := fun n : ℕ => exp (-u*(n : ℝ)^2)) 1).mp
      (show HasSum _ (G 0 u) by simpa using h)
    simpa using he
  rw [show 1 + 2 * G 0 u = G 0 u + 1 + G 0 u by ring]
  apply HasSum.tsum_eq
  apply HasSum.of_nat_of_neg_add_one
  · simpa using h'
  · simpa only [Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, neg_sq] using h
#print axioms theta_int

lemma inversion {x : ℝ} (hx : 0 < x) :
    x * (1 + 2 * G 0 (x^2)) = √π * (1 + 2 * G 0 ((π/x)^2)) := by
  have he := Real.tsum_exp_neg_mul_int_sq (a := x^2/π) (by positivity)
  rw [show -π * (x^2/π) = -(x^2) by field_simp,
      show -π / (x^2/π) = -((π/x)^2) by field_simp,
      theta_int (by positivity), theta_int (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le] at he
  rw [he]
  field_simp
#print axioms inversion

lemma density_eq {x : ℝ} (hx : 0 < x) :
    heightDensity x = 2*x^3 * G 2 (x^2) - 3*x * G 1 (x^2) := by
  unfold heightDensity G
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← ((term_sum 2 (sq_pos_of_pos hx)).mul_left _).tsum_sub
      ((term_sum 1 (sq_pos_of_pos hx)).mul_left _)]
  apply tsum_congr
  intro n
  dsimp [term]
  rw [show -x^2 * ((n : ℝ)+1)^2 = -(((n : ℝ)+1)^2*x^2) by ring]
  ring
#print axioms density_eq

lemma G_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k (z^2)) (-2*x * G (k+1) (x^2)) x := by
  convert! (G_deriv k (sq_pos_of_pos hx)).comp (h := fun y : ℝ => y^2) x ((hasDerivAt_id' x).pow 2) using 1
  norm_num
  ring
#print axioms G_sq

lemma G_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k ((π/z)^2)) (2*π^2/x^3 * G (k+1) ((π/x)^2)) x := by
  have hi : HasDerivAt (fun z : ℝ => π/z) (-π/x^2) x := by
    convert! (hasDerivAt_const x π).div (hasDerivAt_id' x) hx.ne' using 1
    simp
  convert! (G_deriv k (show 0 < (π/x)^2 by positivity)).comp x (hi.pow 2) using 1
  norm_num
  field_simp
#print axioms G_inv

/- Differentiate the inversion identity twice to transform the density. -/

lemma inversion_one {x : ℝ} (hx : 0 < x) :
    1 + 2 * G 0 (x^2) - 4*x^2 * G 1 (x^2) =
    4 * √π * π^2 / x^3 * G 1 ((π/x)^2) := by
  have ha := (hasDerivAt_id' x).fun_mul (((G_sq 0 hx).const_mul 2).const_add 1)
  have hb := (((G_inv 0 hx).const_mul 2).const_add 1).const_mul (√π)
  have he := ha.unique (hb.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with y hy using inversion hy))
  dsimp at he
  field_simp at he ⊢
  linarith
#print axioms inversion_one

lemma density_dual {x : ℝ} (hx : 0 < x) :
    heightDensity x = √π / π^2 * ((π/x)^3 * heightDensity (π/x)) := by
  have ha := (((G_sq 0 hx).const_mul 2).const_add 1).fun_sub
    ((((hasDerivAt_id' x).pow 2).const_mul 4).fun_mul (G_sq 1 hx))
  have hb := ((hasDerivAt_const x (4 * √π * π^2)).div
    ((hasDerivAt_id' x).pow 3) (by dsimp; positivity)).fun_mul (G_inv 1 hx)
  have he := ha.unique (hb.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with y hy using inversion_one hy))
  rw [density_eq hx, density_eq (by positivity)]
  norm_num at he
  field_simp at he ⊢
  linarith
#print axioms density_dual

/- Comparing adjacent moments controls the derivatives on both tails. -/

lemma G_positive (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < G k u := by
  apply (term_sum k hu).tsum_pos (i := 0)
  · intro n; unfold term; positivity
  · unfold term; positivity
#print axioms G_positive

lemma G_grows (k : ℕ) {u : ℝ} (hu : 0 < u) : G k u ≤ G (k+1) u := by
  refine (term_sum k hu).tsum_le_tsum ?_ (term_sum (k+1) hu)
  intro n
  unfold term
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact pow_le_pow_right₀ (by simp) (by omega)
#print axioms G_grows

lemma density_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt heightDensity
    (12*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 3 * G 1 (x^2)) x := by
  have hd := ((((hasDerivAt_id' x).pow 3).const_mul 2).fun_mul (G_sq 2 hx)).fun_sub
    (((hasDerivAt_id' x).const_mul 3).fun_mul (G_sq 1 hx))
  refine HasDerivAt.congr_of_eventuallyEq ?_
    (show heightDensity =ᶠ[𝓝 x] fun y => 2*y^3 * G 2 (y^2) - 3*y * G 1 (y^2) from by
      filter_upwards [Ioi_mem_nhds hx] with y hy using density_eq hy)
  convert! hd using 1
  norm_num
  ring
#print axioms density_deriv

lemma weighted_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t^3 * heightDensity t)
      (x^3 * (18*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 12 * G 1 (x^2))) x := by
  convert! ((hasDerivAt_id' x).pow 3).fun_mul (density_deriv hx) using 1
  norm_num [density_eq hx]
  ring
#print axioms weighted_deriv

lemma tail_negative {x a c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : a ≤ 4*x^2) :
    a*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - c * G 1 (x^2) < 0 := by
  have hp := sq_pos_of_pos hx
  have he : a*x^2 * G 2 (x^2) ≤ (4*x^2)*x^2 * G 3 (x^2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h hp.le) (G_grows 2 hp) (G_positive 2 hp).le
      (by positivity)
  linarith only [he, mul_pos hc (G_positive 1 hp)]
#print axioms tail_negative

lemma right_tail : StrictAntiOn heightDensity (Set.Ici (√3)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x hx
    exact (density_deriv (lt_of_lt_of_le (by positivity : 0 < √3) hx)).continuousAt.continuousWithinAt
  · intro x hx
    have he : √3 ≤ x := interior_subset hx
    have hp : 0 < x := lt_of_lt_of_le (by positivity : 0 < √3) he
    rw [(density_deriv hp).deriv]
    exact tail_negative hp (by norm_num) (by linarith [(sqrt_le_iff.mp he).2])
#print axioms right_tail

-- The inversion formula introduces the weight y³ at y = π / x.
lemma dual_tail : StrictAntiOn (fun y : ℝ => y^3 * heightDensity y) (Set.Ici (π/√2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro y hy
    have hp : 0 < y := lt_of_lt_of_le (by positivity : 0 < π/√2) hy
    exact (weighted_deriv hp).continuousAt.continuousWithinAt
  · intro y hy
    have he : π/√2 ≤ y := interior_subset hy
    have hp : 0 < y := lt_of_lt_of_le (by positivity : 0 < π/√2) he
    have hb := pow_le_pow_left₀ (by positivity) he 2
    rw [div_pow, sq_sqrt (by norm_num)] at hb
    rw [(weighted_deriv hp).deriv]
    apply mul_neg_of_pos_of_neg (by positivity)
    exact tail_negative hp (by norm_num) (by nlinarith [pi_gt_three])
#print axioms dual_tail

lemma left_tail {x : ℝ} (hx : 0 < x) (hl : x < √2) : heightDensity x < heightDensity (√2) := by
  rw [density_dual hx, density_dual (show 0 < √2 by positivity)]
  have he : π/√2 < π/x := div_lt_div_of_pos_left pi_pos hx hl
  exact mul_lt_mul_of_pos_left (dual_tail (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr he.le) he) (by positivity)
#print axioms left_tail

end

end HeightDensityMax

open HeightDensityMax

theorem OMA.solution : OMA.R_oeis_a259899_R2.H1 := by
  have hle : √2 ≤ √3 := sqrt_le_sqrt (by norm_num)
  have hc : ContinuousOn heightDensity (Set.Icc (√2) (√3)) := by
    intro x hx
    exact (density_deriv (lt_of_lt_of_le (by positivity : 0 < √2) hx.1)).continuousAt.continuousWithinAt
  obtain ⟨K, ⟨hlo, hhi⟩, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hle) hc
  have hk : 0 < K := lt_of_lt_of_le (by positivity : 0 < √2) hlo
  refine ⟨K, hk, ?_⟩
  intro x hx
  rcases lt_or_ge x (√2) with h|h
  · exact (left_tail hx h).le.trans (hmax ⟨le_rfl, hle⟩)
  rcases le_or_gt x (√3) with h'|h'
  · exact hmax ⟨h,h'⟩
  · exact (right_tail (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h'.le) h').le.trans
      (hmax ⟨hle,le_rfl⟩)

#print axioms OMA.solution