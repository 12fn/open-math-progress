import Mathlib

/-!
# A259899: A formula for the modal height of Dyck paths

Sources: https://oeis.org/A259899, https://oeis.org/A080936, and
https://oeis.org/A265179 (the exact definition of the slope constant).
-/

namespace OMA.S_oeis_a259899

/-- A path is represented by its heights at times `0, ..., 2*n`. -/
def dyckHeightCount (n height : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun path : Fin (2 * n + 1) → Fin (n + 1) =>
    (path 0).val = 0 ∧
    (path (Fin.last (2 * n))).val = 0 ∧
    (∀ i : Fin (2 * n),
      (path i.castSucc).val + 1 = (path i.succ).val ∨
      (path i.succ).val + 1 = (path i.castSucc).val) ∧
    (∀ i, (path i).val ≤ height) ∧ (∃ i, (path i).val = height))).card

/-- The least height attaining the largest count, over heights `1` to `n`. -/
noncomputable def modalHeight (n : ℕ) : ℕ :=
  sInf {h : ℕ | 1 ≤ h ∧ h ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n h}

/-- The function on positive reals whose maximum defines A265179. -/
noncomputable def heightDensity (x : ℝ) : ℝ :=
  x * ∑' j : ℕ,
    let a := (j : ℝ) + 1
    a ^ 2 * (2 * a ^ 2 * x ^ 2 - 3) * Real.exp (-(a ^ 2 * x ^ 2))

end OMA.S_oeis_a259899



namespace OMA.R_oeis_a259899_R1

open OMA.S_oeis_a259899 Finset Real Filter Topology

set_option maxHeartbeats 3000000 in
theorem scale_exists : ∃ K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
    2 ≤ K^2 ∧ K^2 ≤ 3 := by
  let term (k n : ℕ) (u : ℝ) : ℝ :=
    ((n : ℝ)+1)^(2*k) * exp (-u*((n : ℝ)+1)^2)

  let G (k : ℕ) (u : ℝ) := ∑' n : ℕ, term k n u

  have term_sum (k : ℕ) {u : ℝ} (hu : 0 < u) : Summable (fun n => term k n u) := by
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

  have term_deriv (k n : ℕ) (u : ℝ) :
      HasDerivAt (term k n) (-term (k+1) n u) u := by
    unfold term
    convert! (((hasDerivAt_id' u).neg.mul_const (((n : ℝ)+1)^2)).exp.const_mul
      (((n : ℝ)+1)^(2*k))) using 1
    rw [Nat.mul_add, pow_add]
    dsimp
    ring

  have G_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) :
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

  have theta_int {u : ℝ} (hu : 0 < u) :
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

  have inversion {x : ℝ} (hx : 0 < x) :
      x * (1 + 2 * G 0 (x^2)) = √π * (1 + 2 * G 0 ((π/x)^2)) := by
    have he := Real.tsum_exp_neg_mul_int_sq (a := x^2/π) (by positivity)
    rw [show -π * (x^2/π) = -(x^2) by field_simp,
        show -π / (x^2/π) = -((π/x)^2) by field_simp,
        theta_int (by positivity), theta_int (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le] at he
    rw [he]
    field_simp

  have density_eq {x : ℝ} (hx : 0 < x) :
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

  have G_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun z => G k (z^2)) (-2*x * G (k+1) (x^2)) x := by
    convert! (G_deriv k (sq_pos_of_pos hx)).comp (h := fun y : ℝ => y^2) x ((hasDerivAt_id' x).pow 2) using 1
    norm_num
    ring

  have G_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun z => G k ((π/z)^2)) (2*π^2/x^3 * G (k+1) ((π/x)^2)) x := by
    have hi : HasDerivAt (fun z : ℝ => π/z) (-π/x^2) x := by
      convert! (hasDerivAt_const x π).div (hasDerivAt_id' x) hx.ne' using 1
      simp
    convert! (G_deriv k (show 0 < (π/x)^2 by positivity)).comp x (hi.pow 2) using 1
    norm_num
    field_simp

  have inversion_one {x : ℝ} (hx : 0 < x) :
      1 + 2 * G 0 (x^2) - 4*x^2 * G 1 (x^2) =
      4 * √π * π^2 / x^3 * G 1 ((π/x)^2) := by
    have ha := (hasDerivAt_id' x).fun_mul (((G_sq 0 hx).const_mul 2).const_add 1)
    have hb := (((G_inv 0 hx).const_mul 2).const_add 1).const_mul (√π)
    have he := ha.unique (hb.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with y hy using inversion hy))
    dsimp at he
    field_simp at he ⊢
    linarith

  have density_dual {x : ℝ} (hx : 0 < x) :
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

  have G_positive (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < G k u := by
    apply (term_sum k hu).tsum_pos (i := 0)
    · intro n; unfold term; positivity
    · unfold term; positivity

  have G_grows (k : ℕ) {u : ℝ} (hu : 0 < u) : G k u ≤ G (k+1) u := by
    refine (term_sum k hu).tsum_le_tsum ?_ (term_sum (k+1) hu)
    intro n
    unfold term
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact pow_le_pow_right₀ (by simp) (by omega)

  have density_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt heightDensity
      (12*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 3 * G 1 (x^2)) x := by
    have hd := ((((hasDerivAt_id' x).pow 3).const_mul 2).fun_mul (G_sq 2 hx)).fun_sub
      (((hasDerivAt_id' x).const_mul 3).fun_mul (G_sq 1 hx))
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (show heightDensity =ᶠ[𝓝 x] fun y => 2*y^3 * G 2 (y^2) - 3*y * G 1 (y^2) from by
        filter_upwards [Ioi_mem_nhds hx] with y hy using density_eq hy)
    convert! hd using 1
    norm_num
    ring

  have weighted_deriv {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun t => t^3 * heightDensity t)
        (x^3 * (18*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 12 * G 1 (x^2))) x := by
    convert! ((hasDerivAt_id' x).pow 3).fun_mul (density_deriv hx) using 1
    norm_num [density_eq hx]
    ring

  have tail_negative {x a c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : a ≤ 4*x^2) :
      a*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - c * G 1 (x^2) < 0 := by
    have hp := sq_pos_of_pos hx
    have he : a*x^2 * G 2 (x^2) ≤ (4*x^2)*x^2 * G 3 (x^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h hp.le) (G_grows 2 hp) (G_positive 2 hp).le
        (by positivity)
    linarith only [he, mul_pos hc (G_positive 1 hp)]

  have right_tail : StrictAntiOn heightDensity (Set.Ici (√3)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · intro x hx
      exact (density_deriv (lt_of_lt_of_le (by positivity : 0 < √3) hx)).continuousAt.continuousWithinAt
    · intro x hx
      have he : √3 ≤ x := interior_subset hx
      have hp : 0 < x := lt_of_lt_of_le (by positivity : 0 < √3) he
      rw [(density_deriv hp).deriv]
      exact tail_negative hp (by norm_num) (by linarith [(sqrt_le_iff.mp he).2])

  have dual_tail : StrictAntiOn (fun y : ℝ => y^3 * heightDensity y) (Set.Ici (π/√2)) := by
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

  have left_tail {x : ℝ} (hx : 0 < x) (hl : x < √2) : heightDensity x < heightDensity (√2) := by
    rw [density_dual hx, density_dual (show 0 < √2 by positivity)]
    have he : π/√2 < π/x := div_lt_div_of_pos_left pi_pos hx hl
    exact mul_lt_mul_of_pos_left (dual_tail (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr he.le) he) (by positivity)

  have hle : √2 ≤ √3 := sqrt_le_sqrt (by norm_num)
  have hc : ContinuousOn heightDensity (Set.Icc (√2) (√3)) := by
    intro x hx
    exact (density_deriv (lt_of_lt_of_le (by positivity : 0 < √2) hx.1)).continuousAt.continuousWithinAt
  obtain ⟨K, ⟨hlo, hhi⟩, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hle) hc
  have hk : 0 < K := lt_of_lt_of_le (by positivity : 0 < √2) hlo
  refine ⟨K, hk, ?_, (sqrt_le_iff.mp hlo).2, (le_sqrt hk.le (by norm_num)).mp hhi⟩
  intro x hx
  rcases lt_or_ge x (√2) with h|h
  · exact (left_tail hx h).le.trans (hmax ⟨le_rfl, hle⟩)
  rcases le_or_gt x (√3) with h'|h'
  · exact hmax ⟨h,h'⟩
  · exact (right_tail (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h'.le) h').le.trans
      (hmax ⟨hle,le_rfl⟩)

/- Two facts about adjacent columns. A strict win persists in later rows.
The sign at a particular row is the sign of a second difference of
periodized binomial coefficients. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma walk_comparison :
    let b (t : ℕ) (z : ℤ) : ℝ := if 0 ≤ z then t.choose z.toNat else 0
    let p (t : ℕ) (L z : ℤ) := ∑' j : ℤ, b t (z+j*L)
    let F (n a : ℕ) := p (2*n) (a+2) n - p (2*n) (a+2) (n+1)
    (∀ n m h : ℕ, 1 ≤ h → h < n → n ≤ m →
      dyckHeightCount n h < dyckHeightCount n (h+1) →
      dyckHeightCount m h < dyckHeightCount m (h+1)) ∧
    ∀ n h : ℕ, 1 ≤ h → h < n →
      (dyckHeightCount n h < dyckHeightCount n (h+1) ↔
        0 < F n (h+1) - 2 * F n h + F n (h-1)) := by
  intro bin per F
  -- The edge between the two intervals can only be crossed to the right.
  let J (a b : ℕ) : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun i => if i = 1 then 1 else 0)
      (fun _ v i => if 0 < i ∧ i ≤ a+b+2 then
        v (i-1) + if i = a+1 then 0 else v (i+1)
      else 0)
  have J0 (a b i : ℕ) : J a b 0 i = if i = 1 then 1 else 0 := rfl
  have Js (a b t i : ℕ) : J a b (t+1) i =
      if 0 < i ∧ i ≤ a+b+2 then
        J a b t (i-1) + if i = a+1 then 0 else J a b t (i+1)
      else 0 := rfl
  have left (a b t : ℕ) : J a b t 0 = 0 := by
    cases t <;> simp [J0, Js]

  have right (a b t i : ℕ) (hi : a+b+2 < i) : J a b t i = 0 := by
    cases t <;> simp only [J0, Js] <;> split <;> omega

  have step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+b+2) :
      J a b (t+1) i = J a b t (i-1) + if i = a+1 then 0 else J a b t (i+1) := by
    rw [Js, if_pos ⟨hi, hi'⟩]

  let E (a b t : ℕ) := J a b t (a+b+2)

  have terminal (a b t : ℕ) :
      E a b (t+2) = J a b t (a+b) + if b = 0 then 0 else E a b t := by
    unfold E
    rw [step a b (t+1) (a+b+2) (by omega) (by omega), if_neg (by omega), right a b (t+1) (a+b+2+1) (by omega),
      Nat.add_zero, show a+b+2-1 = a+b+1 by omega, step a b t (a+b+1) (by omega) (by omega)]
    simp

  have diagonal (a b i : ℕ) (hi : i < a+b+2) : 0 < J a b i (i+1) := by
    induction i with
    | zero => simp [J0]
    | succ i ih =>
      rw [step _ _ _ _ (by omega) (by omega), Nat.add_sub_cancel]
      exact Nat.add_pos_left (ih (by omega)) _

  have terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < E a b (a+b+1+2*k) := by
    induction k with
    | zero => exact diagonal a b (a+b+1) (by omega)
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, terminal, if_neg hb.ne']
      exact Nat.add_pos_right _ ih

  have cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B]
      (h₁ : x * v ≤ y * u) (h₂ : x * s ≤ y * r)
      (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
      (x + if A then 0 else p) * (v + if B then 0 else s) ≤
      (y + if A then 0 else q) * (u + if B then 0 else r) := by
    by_cases ha : A <;> by_cases hb : B <;>
      simp only [ha, hb, if_true, if_false, add_zero, add_mul, mul_add] <;> omega

  have compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0)
      (t i j : ℕ) (hij : i ≤ j) (hp : i % 2 = j % 2) :
      J a b (x+t) i * J (a+1) b (y+t) (j+1) ≤
      J (a+1) b (y+t) (i+1) * J a b (x+t) j := by
    induction t generalizing i j with
    | zero =>
      simp only [Nat.add_zero]
      rcases hy with rfl | rfl
      · by_cases hi : i = 1
        · subst i
          by_cases hj : j = 1
          · subst j; exact le_of_eq (mul_comm _ _)
          · have j1 (i : ℕ) : J (a+1) b 1 i = (if 0 < i ∧ i ≤ a+1+b+2 then J (a+1) b 0 (i-1) + if i = a+1+1 then 0 else J (a+1) b 0 (i+1) else 0) := rfl
            interval_cases y <;> simp [j1, J0, show j ≠ 0 by omega, show j ≠ 1 by omega]
        · simp [J0, hi]
      · by_cases hj : j = 0
        · have : i = 0 := by omega
          simp [this, left]
        · simp [J0, hj]
    | succ t ih =>
      by_cases hi : i = 0
      · simp [hi, left]
      by_cases hj : a+b+2 < j
      · rw [right (a+1) b _ (j+1) (by omega), mul_zero]; omega
      by_cases he : i = j
      · subst i; exact le_of_eq (mul_comm _ _)
      simp only [← Nat.add_assoc x t 1, ← Nat.add_assoc y t 1]
      rw [step a b _ i (by omega) (by omega), step (a+1) b _ (j+1) (by omega) (by omega),
        step (a+1) b _ (i+1) (by omega) (by omega), step a b _ j (by omega) (by omega)]
      rw [show i+1-1 = i-1+1 by omega, show j+1-1 = j-1+1 by omega]
      simp only [Nat.add_right_cancel_iff]
      apply cross
      all_goals apply ih <;> omega

  have compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
      E a b (x+t+2) * E (a+1) b (y+t) ≤ E (a+1) b (y+t+2) * E a b (x+t) := by
    have h := compare_space a b x y hy hz t (a+b) (a+b+2) (by omega) (by omega)
    rw [terminal, terminal]
    unfold E
    rw [show a+1+b = a+b+1 by omega, show a+b+1+2 = a+b+2+1 by omega]
    split <;> simp only [add_zero, add_mul] <;> nlinarith only [h]

  let W (a t i : ℕ) := if i ≤ a+1 then J a 0 t i else 0

  have W_zero (a t : ℕ) : W a t 0 = 0 := by simp [W, left]

  have W_out (a t i : ℕ) (hi : a+1 < i) : W a t i = 0 := by
    simp [W, hi.not_ge]

  have W_init (a i : ℕ) : W a 0 i = if i = 1 then 1 else 0 := by
    simp only [W, J0]
    split <;> split <;> omega

  have W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+1) :
      W a (t+1) i = W a t (i-1) + W a t (i+1) := by
    unfold W
    rw [if_pos hi', if_pos (show i-1 ≤ a+1 by omega), step a 0 t i hi (by omega)]
    split <;> split <;> first | rfl | omega

  have J_first (a b t i : ℕ) (hi : i ≤ a+1) : J a b t i = W a t i := by
    induction t generalizing i with
    | zero => simp [J0, W_init]
    | succ t ih =>
      by_cases he : i = 0
      · simp [he, left, W_zero]
      rw [step _ _ _ _ (by omega) (by omega), W_step _ _ _ (by omega) hi, ih _ (by omega)]
      split
      · rw [W_out _ _ (i+1) (by omega)]
      · rw [ih (i+1) (by omega)]

  let C (a b t i : ℕ) := ∑ k ∈ range t, W a (t-1-k) (a+1) * W b k i

  have C_zero (a b t : ℕ) : C a b t 0 = 0 := by simp [C, W_zero]

  have C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b+1) :
      C a b (t+1) i = C a b t (i-1) + C a b t (i+1) +
        if i = 1 then W a t (a+1) else 0 := by
    unfold C
    rw [sum_range_succ', ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro k _
      rw [W_step _ _ _ hi hi', mul_add, show t+1-1-(k+1) = t-1-k by omega]
    · simp [mul_ite, W_init]

  have J_second (a b t i : ℕ) (hi : 0 < i) :
      J a b t (a+1+i) = C a b t i := by
    induction t generalizing i with
    | zero => simp [J0, C, show a+1+i ≠ 1 by omega]
    | succ t ih =>
      by_cases hb : b+1 < i
      · rw [right a b (t+1) (a+1+i) (by omega)]
        simp [C, W_out b _ i hb]
      rw [step _ _ _ _ (by omega) (by omega), if_neg (by omega), C_step _ _ _ _ hi (by omega),
        Nat.add_assoc (a+1) i 1, ih (i+1) (by omega)]
      split
      · subst i
        rw [Nat.add_sub_cancel, J_first _ _ _ _ le_rfl, Nat.sub_self, C_zero]
        omega
      · rw [show a+1+i-1 = a+1+(i-1) by omega, ih (i-1) (by omega)]
        omega

  have E_swap (a b t : ℕ) : E a b t = E b a t := by
    unfold E
    rw [show a+b+2 = a+1+(b+1) by omega, show b+a+2 = b+1+(a+1) by omega,
      J_second _ _ _ _ (by omega), J_second _ _ _ _ (by omega)]
    unfold C
    rw [← sum_range_reflect (fun k => W b (t-1-k) (b+1) * W a k (a+1)) t]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    rw [show t-1-(t-1-k) = k by omega, mul_comm]

  have unfold_walk (h t i : ℕ) (hi : i ≤ h+2) :
      W (h+1) t i = W h t i + C h (h+1) t (h+3-i) := by
    induction t generalizing i with
    | zero => simp [C, W_init]
    | succ t ih =>
      by_cases hz : i = 0
      · subst i
        rw [W_zero (h+1) (t+1), W_zero h (t+1)]
        simp [C, W_out (h+1) _ (h+3) (by omega)]
      rw [W_step _ _ _ (by omega) hi, C_step _ _ _ _ (by omega) (by omega),
        ih (i-1) (by omega), show h+3-(i-1) = h+3-i+1 by omega]
      by_cases ht : i = h+2
      · subst i
        rw [W_out (h+1) t (h+2+1) (by omega), W_out h (t+1) (h+2) (by omega),
          if_pos (by omega), show h+3-(h+2)-1 = 0 by omega, C_zero, show h+2-1 = h+1 by omega]
        omega
      · rw [if_neg (by omega), W_step h t i (by omega) (by omega), ih (i+1) (by omega),
          show h+3-(i+1) = h+3-i-1 by omega]
        omega

  have W_return (h t : ℕ) :
      W (h+1) t 1 = W h t 1 + E h (h+1) t := by
    rw [unfold_walk _ _ _ (by omega)]
    unfold E
    rw [show h+(h+1)+2 = h+1+(h+2) by omega, J_second _ _ _ _ (by omega)]
    rfl

  let P (n h t i : ℕ) : Finset (Fin (t+1) → Fin (n+1)) :=
    univ.filter fun p => (p 0).val = 0 ∧ (p (Fin.last t)).val + 1 = i ∧
      (∀ k : Fin t, (p k.castSucc).val + 1 = (p k.succ).val ∨
        (p k.succ).val + 1 = (p k.castSucc).val) ∧ (∀ k, (p k).val ≤ h)

  have mem_P {n h t i : ℕ} {p : Fin (t+1) → Fin (n+1)} :
      p ∈ P n h t i ↔ (p 0).val = 0 ∧ (p (Fin.last t)).val + 1 = i ∧
      (∀ k : Fin t, (p k.castSucc).val + 1 = (p k.succ).val ∨
        (p k.succ).val + 1 = (p k.castSucc).val) ∧ (∀ k, (p k).val ≤ h) := by
    simp only [P, mem_filter, mem_univ, true_and]

  have trim {n h t i : ℕ} (p : Fin (t+1) → Fin (n+1))
      (q : Fin (t+2) → Fin (n+1)) (hq : ∀ k, q k.castSucc = p k)
      (he : (q (Fin.last (t+1))).val + 1 = i) (hi : i ≤ h+1) :
      q ∈ P n h (t+1) i ↔ p ∈ P n h t (i-1) ∪ P n h t (i+1) := by
    rw [mem_union, mem_P, mem_P, mem_P]
    have he' := he
    change (q (Fin.last t.succ)).val + 1 = i at he
    have hz := hq 0
    rw [Fin.castSucc_zero] at hz
    constructor
    · rintro ⟨h₀, _, hs, hb⟩
      have hs' := fun k : Fin t => hs k.castSucc
      simp only [Fin.succ_castSucc, hq] at hs'
      have hb' : ∀ k, (p k).val ≤ h := fun k => (hq k) ▸ hb k.castSucc
      have hl := hs (Fin.last t)
      rw [hq, Fin.succ_last] at hl
      rw [← hz]
      rcases hl with hl | hl
      · exact Or.inl ⟨h₀, by omega, hs', hb'⟩
      · exact Or.inr ⟨h₀, by omega, hs', hb'⟩
    · rintro (⟨h₀, hl, hs, hb⟩ | ⟨h₀, hl, hs, hb⟩)
      all_goals
        refine ⟨hz ▸ h₀, he, ?_, ?_⟩
        · intro k
          cases k using Fin.lastCases with
          | last => rw [hq, Fin.succ_last]; omega
          | cast k => rw [Fin.succ_castSucc, hq, hq]; exact hs k
        · intro k
          cases k using Fin.lastCases with
          | last => omega
          | cast k => rw [hq]; exact hb k

  have P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h+1) :
      #(P n h (t+1) i) = #(P n h t (i-1)) + #(P n h t (i+1)) := by
    have hd : Disjoint (P n h t (i-1)) (P n h t (i+1)) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      have := (mem_P.mp hp).2.1
      have := (mem_P.mp hp').2.1
      omega
    rw [← card_union_of_disjoint hd]
    let v : Fin (n+1) := ⟨i-1, by omega⟩
    let f : (Fin (t+1) → Fin (n+1)) → Fin (t+2) → Fin (n+1) :=
      fun p => Fin.snoc (α := fun _ => Fin (n+1)) p v
    have hf (p : Fin (t+1) → Fin (n+1)) (k : Fin (t+1)) : f p k.castSucc = p k :=
      Fin.snoc_castSucc (α := fun _ => Fin (n+1)) v p k
    have hl (p : Fin (t+1) → Fin (n+1)) : (f p (Fin.last (t+1))).val + 1 = i := by
      simp only [f, Fin.snoc_last, v]
      omega
    symm
    apply card_bij (fun p _ => f p)
    · exact fun p hp => (trim p _ (hf p) (hl p) hi').mpr hp
    · intro p _ r _ he
      funext k
      simpa only [hf] using congrFun he k.castSucc
    · intro q hq
      let p := fun k : Fin (t+1) => q k.castSucc
      have he := (mem_P.mp hq).2.1
      refine ⟨p, (trim p q (fun _ => rfl) he hi').mp hq, ?_⟩
      funext k
      cases k using Fin.lastCases with
      | last => apply Fin.ext; have := hl p; omega
      | cast k => exact hf p k

  have P_card (n h t i : ℕ) (hn : h ≤ n) : #(P n h t i) = W h t i := by
    induction t generalizing i with
    | zero =>
      rw [W_init]
      split
      next he =>
        subst i
        have hp : P n h 0 1 = {fun _ => 0} := by
          ext p
          rw [mem_P, mem_singleton]
          constructor
          · intro h
            funext k
            rw [show k = 0 by omega]
            exact Fin.ext h.1
          · rintro rfl
            simp
        rw [hp, card_singleton]
      next he =>
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨h₀,hl,_⟩ := mem_P.mp hp
        rw [show Fin.last 0 = 0 by omega] at hl
        omega
    | succ t ih =>
      by_cases hi : 0 < i ∧ i ≤ h+1
      · rw [P_step _ _ _ _ hn hi.1 hi.2, ih, ih, W_step _ _ _ hi.1 hi.2]
      · have hp : P n h (t+1) i = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨_, he, _, hb⟩ := mem_P.mp hp
          specialize hb (Fin.last (t+1))
          omega
        rw [hp, card_empty]
        rcases Nat.eq_zero_or_pos i with rfl | hi'
        · rw [W_zero h (t+1)]
        · rw [W_out h (t+1) i (by omega)]

  have count_E (n h : ℕ) (hn : h+1 ≤ n) :
      dyckHeightCount n (h+1) = E h (h+1) (2*n) := by
    classical
    have he : P n (h+1) (2*n) 1 = P n h (2*n) 1 ∪
        (P n (h+1) (2*n) 1).filter (fun p => ∃ i, (p i).val = h+1) := by
      ext p
      simp only [mem_union, mem_filter, mem_P]
      constructor
      · rintro ⟨h₀, hl, hs, hb⟩
        by_cases hh : ∃ i, (p i).val = h+1
        · exact .inr ⟨⟨h₀,hl,hs,hb⟩,hh⟩
        · push Not at hh
          exact .inl ⟨h₀,hl,hs,fun i => by specialize hh i; specialize hb i; omega⟩
      · rintro (⟨h₀, hl, hs, hb⟩ | ⟨hp, _⟩)
        · exact ⟨h₀, hl, hs, fun i => (hb i).trans (by omega)⟩
        · exact hp
    have hd : Disjoint (P n h (2*n) 1)
        ((P n (h+1) (2*n) 1).filter (fun p => ∃ i, (p i).val = h+1)) := by
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨i, hpi⟩ := (mem_filter.mp hp').2
      have := (mem_P.mp hp).2.2.2 i
      omega
    have hc := congrArg Finset.card he
    rw [card_union_of_disjoint hd, P_card _ _ _ _ hn, P_card _ h _ _ (by omega), W_return] at hc
    rw [Nat.add_left_cancel hc]
    simp only [dyckHeightCount, P, filter_filter, and_assoc, Nat.succ.injEq]

  have count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < dyckHeightCount n h := by
    obtain _ | h := h
    · omega
    rw [count_E n h hn, show 2*n = h+(h+1)+1+2*(n-(h+1)) by omega]
    exact terminal_pos _ _ _ (by omega)

  have middle_pos (n h : ℕ) (hn : h+2 ≤ n) : 0 < E (h+1) (h+1) (2*n-1) := by
    rw [show 2*n-1 = h+1+(h+1)+1+2*(n-(h+2)) by omega]
    exact terminal_pos _ _ _ (by omega)

  have chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p)
      (hu : 0 < u) (hv : 0 < v) : x * q ≤ y * p := by
    apply le_of_mul_le_mul_right _ (Nat.mul_pos hu hv)
    calc
      _ = (x * v) * (u * q) := by ring
      _ ≤ (y * u) * (v * p) := Nat.mul_le_mul h₁ h₂
      _ = _ := by ring

  have compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) :
      dyckHeightCount (n+1) h * dyckHeightCount n (h+1) ≤
      dyckHeightCount n h * dyckHeightCount (n+1) (h+1) := by
    obtain _ | h := h
    · omega
    rw [count_E _ h (by omega), count_E _ (h+1) hn, count_E _ h (by omega),
      count_E _ (h+1) (by omega), E_swap (h+1) (h+2), E_swap (h+1) (h+2)]
    refine chain_ratio ?_ ?_ (middle_pos (n+1) h (by omega)) (middle_pos n h hn)
    · have he := compare_time h (h+1) 1 0 (by omega) (by omega) (2*n-1)
      rw [show 1+(2*n-1) = 2*n by omega, zero_add, show 2*n-1+2 = 2*(n+1)-1 by omega,
        show 2*n+2 = 2*(n+1) by omega, mul_comm (E _ _ (2*(n+1)-1))] at he
      exact he
    · have he := compare_time (h+1) (h+1) 0 1 (by omega) (by omega) (2*n-1)
      rw [show 1+(2*n-1) = 2*n by omega, zero_add, show 2*n-1+2 = 2*(n+1)-1 by omega,
        show 2*n+2 = 2*(n+1) by omega, mul_comm (E (h+1+1) _ (2*(n+1)))] at he
      exact he

  have compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m) :
      dyckHeightCount m h * dyckHeightCount n (h+1) ≤
      dyckHeightCount n h * dyckHeightCount m (h+1) := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have he := compare_next m h hh (by omega)
      rw [mul_comm (dyckHeightCount m h)] at he
      rw [mul_comm (dyckHeightCount n h)] at ih
      rw [mul_comm (dyckHeightCount n h)]
      exact chain_ratio he ih (count_pos m h hh (by omega))
        (count_pos m (h+1) (by omega) (by omega))

  have higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m)
      (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
      dyckHeightCount m h < dyckHeightCount m (h+1) := by
    have hc := compare_rows n m h hh hn hm
    by_contra! he
    exact (not_lt_of_ge hc) <| calc
      _ ≤ dyckHeightCount n h * dyckHeightCount m h := Nat.mul_le_mul_left _ he
      _ = _ := mul_comm _ _
      _ < _ := Nat.mul_lt_mul_of_pos_left hwin (count_pos _ _ hh (by omega))

  have bin_vanish (t : ℕ) (z : ℤ) (h : z < 0 ∨ (t : ℤ) < z) : bin t z = 0 := by
    unfold bin
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · rfl

  have bin_reflect (t : ℕ) (z : ℤ) : bin t (t-z) = bin t z := by
    by_cases h : 0 ≤ z ∧ z ≤ (t : ℤ)
    · simp only [bin]
      rw [if_pos (by omega), if_pos h.1,
        Nat.choose_symm_of_eq_add (show t = ((t : ℤ)-z).toNat + z.toNat by omega)]
    · rw [bin_vanish t _ (by omega), bin_vanish t _ (by omega)]

  have bin_pascal (t : ℕ) (z : ℤ) : bin (t+1) z = bin t (z-1) + bin t z := by
    rcases lt_trichotomy z 0 with h|rfl|h
    · rw [bin_vanish _ _ (.inl h), bin_vanish _ _ (.inl (by omega)), bin_vanish _ _ (.inl h)]
      simp
    · simp [bin]
    · simp only [bin]
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
        show z.toNat = (z-1).toNat+1 by omega, Nat.choose_succ_succ, Nat.cast_add]


  have per_sum (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
      Summable (fun j : ℤ => bin t (z+j*L)) := by
    apply summable_of_ne_finset_zero (s := Icc (-(z.natAbs : ℤ)) (t+z.natAbs : ℤ))
    intro j hj
    rw [mem_Icc] at hj
    apply bin_vanish
    rcases le_or_gt 0 j with h|h
    · have := mul_le_mul_of_nonneg_left hL h
      omega
    · have := mul_le_mul_of_nonpos_left hL h.le
      omega

  have per_step (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
      per (t+1) L z = per t L (z-1) + per t L z := by
    unfold per
    rw [← (per_sum t hL _).tsum_add (per_sum t hL _)]
    apply tsum_congr
    intro j
    rw [bin_pascal, show z+j*L-1 = z-1+j*L by ring]

  have per_symm (t : ℕ) (L z : ℤ) : per t L (t-z) = per t L z := by
    unfold per
    rw [← (Equiv.neg ℤ).tsum_eq (fun j => bin t (z+j*L))]
    apply tsum_congr
    intro j
    change bin t _ = bin t (z+ -j*L)
    rw [show (t : ℤ)-z+j*L = t-(z+ -j*L) by ring, bin_reflect]

  have per_shift (t : ℕ) (L z : ℤ) : per t L (z+L) = per t L z := by
    unfold per
    rw [← (Equiv.addRight 1).tsum_eq (fun j => bin t (z+j*L))]
    apply tsum_congr
    intro j
    change bin t _ = bin t (z+(j+1)*L)
    rw [show z+L+j*L = z+(j+1)*L by ring]

  have per_init {L z : ℤ} (hz : 0 ≤ z) (hz' : z < L) :
      per 0 L z = if z = 0 then 1 else 0 := by
    unfold per
    rw [tsum_eq_single 0]
    · simp only [zero_mul, add_zero]
      split
      · subst z; simp [bin]
      · exact bin_vanish _ _ (by omega)
    · intro j hj
      apply bin_vanish
      rcases lt_or_gt_of_ne hj with h|h
      · have := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) (show 0 ≤ L by omega)
        omega
      · have := mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (show 0 ≤ L by omega)
        omega

  have images (a t i : ℕ) (z : ℤ) (hi : i ≤ a+2) (hz : 2*z = (t:ℤ)+i-1) :
      (W a t i : ℝ) = per t (a+2) z - per t (a+2) (z+1) := by
    induction t generalizing z i with
    | zero =>
      rw [W_init, per_init (by omega) (by omega), per_init (by omega) (by omega)]
      split_ifs <;> first | omega | norm_num
    | succ t ih =>
      by_cases h₀ : i = 0
      · subst i
        rw [W_zero a (t+1), show z+1 = ((t+1 : ℕ) : ℤ)-z by omega, per_symm]
        simp
      by_cases h₁ : i = a+2
      · rw [W_out a (t+1) i (by omega), show z+1 = ((t+1 : ℕ) : ℤ)-z+(a+2) by omega,
          per_shift, per_symm]
        simp
      rw [W_step _ _ _ (by omega) (by omega), Nat.cast_add,
        ih (i-1) (z-1) (by omega) (by omega), ih (i+1) z (by omega) (by omega),
        per_step t (by omega) z, per_step t (by omega) (z+1), sub_add_cancel, add_sub_cancel_right]
      ring

  refine ⟨higher_later, ?_⟩
  intro n h hh hn
  obtain _ | h := h
  · omega
  have value (a : ℕ) : F n a = (W a (2*n) 1 : ℝ) :=
    (images a (2*n) 1 n (by omega) (by omega)).symm
  rw [value, value, value, Nat.add_sub_cancel, W_return (h+1), W_return h,
    count_E n h (by omega), count_E n (h+1) hn, Nat.cast_add, Nat.cast_add]
  rw [← Nat.cast_lt (α := ℝ)]
  have diff_sign (x y z : ℝ) : y < z ↔ 0 < x + y + z - 2 * (x + y) + x := by
    constructor <;> intro hd <;> linarith
  exact diff_sign _ _ _

lemma mode_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ modalHeight n ∧ modalHeight n ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n) := by
  unfold modalHeight
  apply Nat.sInf_mem (s := {h : ℕ | 1 ≤ h ∧ h ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n h})
  obtain ⟨k, hk, hmax⟩ := exists_max_image (Icc 1 n) (dyckHeightCount n)
    ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  exact ⟨k, (mem_Icc.mp hk).1, (mem_Icc.mp hk).2, fun i hi hi' => hmax i (mem_Icc.mpr ⟨hi, hi'⟩)⟩

lemma mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
    dyckHeightCount n k < dyckHeightCount n (modalHeight n) := by
  by_contra! h
  obtain ⟨_, hm, hmax⟩ := mode_spec n hn
  apply hkn.not_ge
  unfold modalHeight
  apply Nat.sInf_le
  exact ⟨hk, hkn.le.trans hm, fun j hj hj' => (hmax j hj hj').trans h⟩

lemma peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hl : ∀ i, 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i+1))
    (hr : ∀ i, k ≤ i → i < n → dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    modalHeight n = k := by
  obtain ⟨ha, hb, hm⟩ := mode_spec n (by omega)
  rcases lt_trichotomy (modalHeight n) k with h|h|h
  · exact ((hl _ ha h).not_ge (hm _ (by omega) (by omega))).elim
  · exact h
  · have hle : ∀ i, k ≤ i → i ≤ n → dyckHeightCount n i ≤ dyckHeightCount n k := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i hi ih => exact fun hi' => (hr i hi hi').trans (ih (by omega))
    exact ((mode_strict n k (by omega) hk h).not_ge (hle _ h.le hb)).elim

/-- A small positive discrepancy determines a single residue class for X.
Use the least denominator attaining the best error up to 3X. -/
lemma record_class (α β : ℝ) (X : ℕ) (n : ℕ) (hx : 0 < X)
    (hr : 0 < X*α-n-β) (hg : (X:ℝ)*(X*α-n-β) ≤ 0.10471295192345) :
    let e (j : ℕ) := |j*α - round (j*α)|
    ∃ m : ℕ, 0 < m ∧ m ≤ 3*X ∧ e m ≤ 1 / (3*(X:ℝ)+1) ∧
      (∀ j : ℕ, 0 < j → j < m → e m < e j) ∧
      round (m*α) * (X:ℤ) ≡ ⌊(m:ℝ)*β+2/3⌋ [ZMOD (m:ℤ)] := by
  intro e
  let U := Icc 1 (3*X)
  obtain ⟨i,hi,hle⟩ := U.exists_min_image e
    ⟨1,mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let T := U.filter fun j => e j = e i
  have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  let m := T.min' ht
  obtain ⟨hm,he⟩ := mem_filter.mp (T.min'_mem ht)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  have he' : e m ≤ 1/(3*(X:ℝ)+1) := by
    obtain ⟨k,hk,hk',h⟩ := Real.exists_nat_abs_mul_sub_round_le α (show 0 < 3*X by omega)
    rw [he]
    push_cast at h
    exact (hle k (mem_Icc.mpr ⟨hk,hk'⟩)).trans h
  refine ⟨m,hl,hu,he',?_,?_⟩
  · intro j hj hj'
    have hmem : j ∈ U := mem_Icc.mpr ⟨hj,hj'.le.trans hu⟩
    rw [he]
    refine lt_of_le_of_ne (hle _ hmem) ?_
    intro hh
    exact hj'.not_ge (T.min'_le _ (mem_filter.mpr ⟨hmem,hh.symm⟩))
  have hm' : (m:ℝ) ≤ 3*X := by exact_mod_cast hu
  have h1 : (m:ℝ)*(X*α-n-β) < 0.33 := by
    linarith only [hg,mul_le_mul_of_nonneg_right hm' hr.le]
  have h2 : |(X:ℝ)*(m*α-round (m*α))| < 1/3 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)) ?_
    rw [mul_one_div,div_lt_iff₀ (by positivity)]
    linarith
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hr.le
  rw [abs_lt] at h2
  have h4 : ⌊(m:ℝ)*β+2/3⌋ = round (m*α)*(X:ℤ) - m*n := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith only [h1,h2,h3]
  rw [h4, Int.modEq_iff_dvd]
  exact ⟨-(n:ℤ), by ring⟩

/-- Pass from a local comparison to the least maximizer. Each threshold
needs only its ceiling and the immediately preceding integer. -/
lemma recover {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (local_sign : ∀ n h : ℕ, 1 ≤ h → h < n →
      let d := (((h:ℝ)+2)^2-q)/s - n
      (-1:ℝ) < d → d ≤ 1 →
        (dyckHeightCount n h < dyckHeightCount n (h+1) ↔ d ≤ 0)) :
    ∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧ (modalHeight n : ℤ) = ⌊√(s*n+q) + (-1)⌋ := by
  have hs₀ : 0 < s := by linarith
  let x (h : ℕ) := (((h:ℝ)+2)^2-q)/s
  have above (h : ℕ) (hh : 1 ≤ h) : (h:ℝ) < x h := by
    unfold x
    rw [lt_div_iff₀ hs₀]
    have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
    nlinarith
  have higher := walk_comparison.1
  have win (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
      dyckHeightCount n h < dyckHeightCount n (h+1) ↔ x h ≤ n := by
    let b := ⌈x h⌉₊
    have hx := above h hh
    have hb : x h ≤ b := Nat.le_ceil _
    have hi : (b:ℝ) < x h + 1 := Nat.ceil_lt_add_one (by linarith)
    have hhb : h < b := by exact_mod_cast hx.trans_le hb
    constructor
    · intro hw
      by_contra! hlt
      have hn' : n < b := by exact_mod_cast hlt.trans_le hb
      have he : ((b-1:ℕ):ℝ) = b-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
      have hl := (local_sign (b-1) h hh (by omega)
        (by change -1 < x h - _; linarith) (by change x h - _ ≤ 1; linarith)).mp
          (higher n (b-1) h hh hn (by omega) hw)
      change x h - _ ≤ 0 at hl
      linarith
    · intro hle
      have hbn : b ≤ n := Nat.ceil_le.mpr hle
      exact higher b n h hh hhb hbn ((local_sign b h hh hhb
        (by change -1 < x h - _; linarith) (by change x h - _ ≤ 1; linarith)).mpr
          (sub_nonpos.mpr hb))
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ s*n+q := by nlinarith
  let m := ⌊√(s*n+q) + (-1)⌋
  have boundary (h : ℕ) : x h ≤ n ↔ (h:ℤ) < m := by
    unfold x m
    rw [div_le_iff₀ hs₀, ← Int.add_one_le_iff, Int.le_floor]
    push_cast
    rw [show (h:ℝ)+1 ≤ √(s*n+q)+ -1 ↔ (h:ℝ)+2 ≤ √(s*n+q) by
      constructor <;> intro <;> linarith, Real.le_sqrt (by positivity) hp]
    constructor <;> intro <;> linarith
  have hlo : (0:ℤ) < m := by
    rw [← Int.natCast_zero, ← boundary]
    unfold x
    rw [div_le_iff₀ hs₀]
    push_cast
    nlinarith
  have hhi : m ≤ n := le_of_not_gt fun h => (above n hn).not_ge ((boundary n).mpr h)
  have he : modalHeight n = m.toNat := by
    apply peak n _ (by omega) (by omega)
    · intro i hi hi'
      rw [win n i hi (by omega),boundary]
      omega
    · intro i hi hi'
      apply le_of_not_gt
      rw [win n i (by omega) hi',boundary]
      omega
  exact ⟨hp, by rw [he]; exact Int.toNat_of_nonneg hlo.le⟩

/- The Gaussian moments give the shift q from the first correction to the
adjacent-column comparison. The next correction puts the critical scaled
discrepancy near 0.104712951923453954. We split just below it, so the local
sign test retains the narrow transition region. -/

/-- One-sided approximation by squares in a specified residue class.
Here m runs only through strict records for the nearest-integer error. -/
def H1 : Prop :=
  ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
    let s := K^2
    let G (k : ℕ) := ∑' j : ℕ, ((j:ℝ)+1)^(2*k) * exp (-s*((j:ℝ)+1)^2)
    let C := 4*s^2*G 4 - 20*s*G 3 + 15*G 2
    let B := ((-2*s^4+4*s^3)/3)*G 5 + (2*s^3/3-10*s^2)*G 4 +
      (19*s^2/2+15*s)*G 3 + (-s-5/2)*G 2 + (-7/2)*G 1
    let q := 5*s/2 + B/C
    let α := 1/s
    let β := q/s
    let e (j : ℕ) := |j*α - round (j*α)|
    3 ≤ q ∧ q ≤ 4 ∧
    ∀ L n m : ℕ, 18*10^99 < L →
      let X : ℕ := L^2
      0 < m → m ≤ 3*X → e m ≤ 1 / (3*(X:ℝ)+1) →
      (∀ j : ℕ, 0 < j → j < m → e m < e j) →
      round (m*α) * (X:ℤ) ≡ ⌊(m:ℝ)*β+2/3⌋ [ZMOD (m:ℤ)] →
      0 < X*α-n-β → 0.10471295192345 < (X:ℝ)*(X*α-n-β)

/-- Local sign of a second difference. Each sum defining p has finite support.
Only the two rows with -1 < d ≤ 1 are tested for each h. For large h
the small positive discrepancies handled by H1 are excluded. -/
def H2 : Prop :=
  ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
    let s := K^2
    let G (k : ℕ) := ∑' j : ℕ, ((j:ℝ)+1)^(2*k) * exp (-s*((j:ℝ)+1)^2)
    let C := 4*s^2*G 4 - 20*s*G 3 + 15*G 2
    let B := ((-2*s^4+4*s^3)/3)*G 5 + (2*s^3/3-10*s^2)*G 4 +
      (19*s^2/2+15*s)*G 3 + (-s-5/2)*G 2 + (-7/2)*G 1
    let q := 5*s/2 + B/C
    let α := 1/s
    let β := q/s
    let b (t : ℕ) (z : ℤ) : ℝ := if 0 ≤ z then t.choose z.toNat else 0
    let p (t : ℕ) (L z : ℤ) := ∑' j : ℤ, b t (z+j*L)
    let F (n a : ℕ) := p (2*n) (a+2) n - p (2*n) (a+2) (n+1)
    ∀ n h : ℕ, 1 ≤ h → h < n →
      let X : ℕ := (h+2)^2
      let d := X*α-n-β
      (-1:ℝ) < d → d ≤ 1 →
      (18*10^99 < h+2 → 0 < d → 0.10471295192345 < (X:ℝ)*d) →
      (0 < F n (h+1) - 2 * F n h + F n (h-1) ↔ d ≤ 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259899.main := by
  intro ha hb
  obtain ⟨K,hk,hm,hs,hs'⟩ := scale_exists
  obtain ⟨hq,hq',gap⟩ := ha K hk hm
  refine ⟨K,_, -1,hk,hm,recover hs hs' hq hq' ?_⟩
  intro n h hh hn d hd hd'
  rw [walk_comparison.2 n h hh hn]
  have expressed (q : ℝ) : (((h:ℝ)+2)^2-q)/K^2 - n =
      (((h+2)^2 : ℕ):ℝ) * (1/K^2) - n - q/K^2 := by
    push_cast
    ring
  unfold d at hd hd' ⊢
  rw [expressed] at hd hd' ⊢
  apply hb K hk hm n h hh hn hd hd'
  intro hl hp
  by_contra! hg
  obtain ⟨m,h₁,h₂,h₃,h₄,h₅⟩ := record_class _ _ ((h+2)^2) n (by positivity) hp hg
  exact hg.not_gt (gap (h+2) n m hl h₁ h₂ h₃ h₄ h₅ hp)

end OMA.R_oeis_a259899_R1
