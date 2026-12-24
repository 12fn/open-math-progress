import Mathlib

/-!
# Matching the moments of the uniform law with mixed digits

Let `p_1, …, p_n ≥ 2` be integers, and let `X_1, …, X_n` be independent, where `X_j` is uniform on
`p_j - 1, p_j - 3, …, 1 - p_j`. This file proves Conjecture 6 of G. Kuperberg, "Special moments"
(Adv. in Appl. Math. 34 (2005), 853-870).

* `conjecture_six`: there are unique `a_1 > … > a_n > 0` such that the first `2n` moments of
  `a_1 X_1 + … + a_n X_n` agree with those of the uniform law on `[-1, 1]`, and
  `∑ (p_j - 1) |a_j - 1 / (p_1 ⋯ p_j)| < 1 / (p_1 ⋯ p_n)`.
* `Matching.sum_dist_le`: the inequality with the factor `4/5` on the right side.
* `existsUnique_order`: one solution for every order of the indices.
* `Matching.ruler`, `Matching.dictionary`: the geometric interpretation.
* `system_existsUnique`, `sum_dist_le`: the same for the system
  `∑ (P_j ^ k - 1) x_j ^ k = 1`, `k = 1, …, n`, with real `P_j ≥ 4`.
* `moments_iff_system`: the moments agree if and only if the `x_j = a_j ^ 2`, `P_j = p_j ^ 2` solve
  this system.

From Section 2 to Section 9 the unknowns are numbered from the smallest one:
`0 < y 0 < y 1 < … < y (n-1) < y n = 1`, and `Q i` belongs to `y i`. The proof uses ratios: with
`s i = y i / y (i+1)` and `w i = Q i * s i`, the system is a fixed point equation
`w i = 1 + (-1)^i * R i`, where `R i` is an explicit product of functions of the ratios
(`link`). On a small box the right side is a contraction (Section 7). Every ordered solution lies in
this box (Sections 3 to 5).
-/
open Finset
noncomputable section
namespace SpecialMoments

/-! ## 1. Logarithmic derivatives of power series -/

section LogDeriv
open PowerSeries

/-- `X · f'`. -/
def theta (f : ℝ⟦X⟧) : ℝ⟦X⟧ := X * PowerSeries.derivative ℝ f

lemma theta_mul (f g : ℝ⟦X⟧) : theta (f * g) = theta f * g + f * theta g := by
  simp only [theta, Derivation.leibniz, smul_eq_mul]; ring

lemma theta_sub (f g : ℝ⟦X⟧) : theta (f - g) = theta f - theta g := by
  simp only [theta, map_sub]; ring

lemma coeff_theta (f : ℝ⟦X⟧) (k : ℕ) : coeff k (theta f) = k * coeff k f := by
  cases k with
  | zero => simp [theta]
  | succ k => simp only [theta, coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

lemma theta_one : theta 1 = 0 := by simp [theta]

/-- Two power series with constant coefficient 1 agree below degree `N` if and only if their
logarithmic derivatives do. -/
lemma logDeriv_dvd_iff {f g F G : ℝ⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hF : theta f = f * F) (hG : theta g = g * G) (N : ℕ) :
    X ^ N ∣ f - g ↔ X ^ N ∣ F - G := by
  have key : theta (f - g) = (f - g) * F + g * (F - G) := by rw [theta_sub, hF, hG]; ring
  have hF0 : constantCoeff F = 0 := by
    have := congrArg (coeff 0) hF
    rw [coeff_theta] at this
    simpa [hf] using this.symm
  have hu : IsUnit g := by rw [PowerSeries.isUnit_iff_constantCoeff, hg]; exact isUnit_one
  constructor
  · intro h
    have h1 : X ^ N ∣ theta (f - g) := by
      rw [X_pow_dvd_iff] at h ⊢
      intro m hm; rw [coeff_theta, h m hm, mul_zero]
    have h2 : X ^ N ∣ g * (F - G) := by
      have := dvd_sub h1 (h.mul_right F)
      rwa [key, add_sub_cancel_left] at this
    exact (hu.dvd_mul_left).1 h2
  · intro h
    have : ∀ m ≤ N, X ^ m ∣ f - g := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 : X ^ (m + 1) ∣ theta (f - g) := by
          rw [key]
          refine dvd_add ?_ (((pow_dvd_pow X hm).trans h).mul_left g)
          rw [pow_succ]
          exact mul_dvd_mul h1 (X_dvd_iff.2 hF0)
        rw [X_pow_dvd_iff] at h1 h2 ⊢
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact h1 k hk
        · rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp [hf, hg]
          · have := h2 k (by omega)
            rw [coeff_theta] at this
            rcases mul_eq_zero.1 this with h | h
            · exact absurd (Nat.cast_eq_zero.1 h) (by omega)
            · exact h
    exact this N le_rfl

lemma theta_prod {ι : Type*} (s : Finset ι) (f F : ι → ℝ⟦X⟧) (h : ∀ i ∈ s, theta (f i) = f i * F i) :
    theta (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, F i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [theta_one]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, theta_mul, h a (mem_insert_self _ _),
      ih fun i hi => h i (mem_insert_of_mem hi)]
    ring

/-- The logarithmic derivative of `1 - c X`. -/
def geo (c : ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun k => if k = 0 then 0 else -c ^ k

lemma theta_linear (c : ℝ) : theta (1 - PowerSeries.C c * X) = (1 - PowerSeries.C c * X) * geo c := by
  ext k
  rw [coeff_theta, sub_mul, one_mul, mul_assoc, map_sub, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul]
  rcases k with _ | _ | k
  · simp [geo]
  · simp [geo, coeff_X, PowerSeries.coeff_one, coeff_succ_X_mul]
  · simp only [geo, coeff_X, PowerSeries.coeff_one, coeff_succ_X_mul, coeff_mk]
    simp; ring
end LogDeriv

/-! ## 2. Power sums and the polynomial identity -/

/-- The system (1) together with the order: `y 0 < y 1 < … < y (n-1)` are the unknowns, numbered
from the smallest one, and `y n = 1`. -/
structure Sol (n : ℕ) (Q y : ℕ → ℝ) : Prop where
  one : y n = 1
  pos : ∀ i < n, 0 < y i
  lt : ∀ i, i + 1 < n → y i < y (i + 1)
  eq : ∀ k, 1 ≤ k → k ≤ n → ∑ i ∈ range n, (Q i ^ k - 1) * y i ^ k = 1

/-- The polynomial identity (2). -/
def PolyId (n : ℕ) (Q y : ℕ → ℝ) : Prop :=
  ∀ z : ℝ, z * ∏ i ∈ range n, (z - Q i * y i) =
    ∏ k ∈ range (n + 1), (z - y k) + (-1) ^ n * ∏ i ∈ range n, y i

section
open Polynomial

lemma powerSum_iff_dvd (n : ℕ) (Q y : ℕ → ℝ) (h1 : y n = 1) :
    (∀ k, 1 ≤ k → k ≤ n → ∑ i ∈ range n, (Q i ^ k - 1) * y i ^ k = 1) ↔
    (X : ℝ[X]) ^ (n + 1) ∣ ∏ i ∈ range n, (1 - C (Q i * y i) * X) -
      ∏ k ∈ range (n + 1), (1 - C (y k) * X) := by
  have hc : ∀ (m : ℕ) (c : ℕ → ℝ), ((∏ i ∈ range m, (1 - C (c i) * X) : ℝ[X]) : PowerSeries ℝ) =
      ∏ i ∈ range m, (1 - PowerSeries.C (c i) * PowerSeries.X) := by
    intro m c
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    simp
  have hcc : ∀ (m : ℕ) (c : ℕ → ℝ), PowerSeries.constantCoeff
      (∏ i ∈ range m, (1 - PowerSeries.C (c i) * PowerSeries.X) : PowerSeries ℝ) = 1 := by
    intro m c; simp [map_prod]
  have h2 := logDeriv_dvd_iff (hcc n fun i => Q i * y i) (hcc (n + 1) y)
    (theta_prod _ _ _ fun i _ => theta_linear (Q i * y i))
    (theta_prod _ _ _ fun i _ => theta_linear (y i)) (n + 1)
  rw [← hc, ← hc] at h2
  have h3 : (X : ℝ[X]) ^ (n + 1) ∣ ∏ i ∈ range n, (1 - C (Q i * y i) * X) -
      ∏ k ∈ range (n + 1), (1 - C (y k) * X) ↔ (PowerSeries.X : PowerSeries ℝ) ^ (n + 1) ∣
      ((∏ i ∈ range n, (1 - C (Q i * y i) * X) : ℝ[X]) : PowerSeries ℝ) -
      ((∏ k ∈ range (n + 1), (1 - C (y k) * X) : ℝ[X]) : PowerSeries ℝ) := by
    rw [Polynomial.X_pow_dvd_iff, PowerSeries.X_pow_dvd_iff]
    simp only [map_sub, Polynomial.coeff_coe, Polynomial.coeff_sub]
  rw [h3, h2, PowerSeries.X_pow_dvd_iff]
  have h4 : ∀ k, 1 ≤ k → (PowerSeries.coeff k (∑ i ∈ range n, geo (Q i * y i) -
      ∑ i ∈ range (n + 1), geo (y i)) = 0 ↔ ∑ i ∈ range n, (Q i ^ k - 1) * y i ^ k = 1) := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    rw [sum_range_succ]
    simp only [map_sub, map_add, map_sum, geo, PowerSeries.coeff_mk, hk0, if_false, h1,
      one_pow, sum_neg_distrib, sub_mul, one_mul, sum_sub_distrib, mul_pow]
    constructor <;> intro h <;> linarith
  constructor
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [geo]
    · exact (h4 k hk0).2 (h k hk0 (by omega))
  · intro h k hk hkn
    exact (h4 k hk).1 (h k (by omega))

lemma eval_rev (m : ℕ) (c : ℕ → ℝ) {z : ℝ} (hz : z ≠ 0) :
    z ^ m * eval z⁻¹ (∏ i ∈ range m, (1 - C (c i) * X)) = ∏ i ∈ range m, (z - c i) := by
  have : z ^ m = ∏ _i ∈ range m, z := by simp
  rw [eval_prod, this, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp; field_simp

theorem powerSum_iff_polyId (n : ℕ) (Q y : ℕ → ℝ) (h1 : y n = 1) :
    (∀ k, 1 ≤ k → k ≤ n → ∑ i ∈ range n, (Q i ^ k - 1) * y i ^ k = 1) ↔ PolyId n Q y := by
  rw [powerSum_iff_dvd n Q y h1]
  constructor
  · intro h
    have hdeg : ∀ (m : ℕ) (c : ℕ → ℝ), (∏ i ∈ range m, (1 - C (c i) * X) : ℝ[X]).natDegree ≤ m := by
      intro m c
      refine (natDegree_prod_le _ _).trans ?_
      calc _ ≤ ∑ i ∈ range m, 1 := sum_le_sum fun i _ => by
            refine (natDegree_sub_le _ _).trans ?_
            simp only [natDegree_one, zero_le, sup_of_le_right]
            exact (natDegree_C_mul_le _ _).trans natDegree_X_le
        _ = m := by simp
    set D := ∏ i ∈ range n, (1 - C (Q i * y i) * X) - ∏ k ∈ range (n + 1), (1 - C (y k) * X) with hD
    have hDd : D.natDegree ≤ n + 1 :=
      (natDegree_sub_le _ _).trans (max_le ((hdeg _ _).trans (by omega)) (hdeg _ _))
    have hDc : D = C (D.coeff (n + 1)) * X ^ (n + 1) := by
      ext k
      rw [coeff_C_mul, coeff_X_pow]
      rcases lt_trichotomy k (n + 1) with hk | hk | hk
      · rw [(Polynomial.X_pow_dvd_iff.1 h) k hk]; simp [hk.ne]
      · simp [hk]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [hk.ne']
    set c := D.coeff (n + 1)
    have h2 : ∀ z : ℝ, z ≠ 0 → z * ∏ i ∈ range n, (z - Q i * y i) -
        ∏ k ∈ range (n + 1), (z - y k) = c := by
      intro z hz
      rw [← eval_rev n _ hz, ← eval_rev (n + 1) _ hz, ← mul_assoc, ← pow_succ', ← mul_sub,
        ← eval_sub, ← hD, hDc]
      simp; field_simp
    have h3 : (fun z : ℝ => z * ∏ i ∈ range n, (z - Q i * y i) -
        ∏ k ∈ range (n + 1), (z - y k)) = fun _ => c := by
      refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (by fun_prop) continuous_const ?_
      intro z hz; exact h2 z hz
    intro z
    have h4 := congrFun h3 z
    have h5 := congrFun h3 0
    simp only [prod_range_succ _ n, h1, zero_mul, zero_sub, prod_neg, card_range] at h4 h5 ⊢
    linarith
  · intro h
    have : ∏ i ∈ range n, (1 - C (Q i * y i) * X) - ∏ k ∈ range (n + 1), (1 - C (y k) * X) =
        C ((-1) ^ n * ∏ i ∈ range n, y i) * X ^ (n + 1) := by
      refine Polynomial.funext fun t => ?_
      rcases eq_or_ne t 0 with rfl | ht
      · simp [eval_prod]
      · have hz : t⁻¹ ≠ 0 := inv_ne_zero ht
        have e1 := eval_rev n (fun i => Q i * y i) hz
        have e2 := eval_rev (n + 1) y hz
        have e3 := h t⁻¹
        rw [← e1, ← e2, inv_inv] at e3
        rw [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        rw [← mul_assoc, ← pow_succ', inv_pow] at e3
        have : t ^ (n + 1) ≠ 0 := pow_ne_zero _ ht
        field_simp at e3
        linarith
    rw [this]; exact dvd_mul_left _ _
end

/-! ## 3. Interlacing -/

/-- A product of affine functions, positive on `[a, c]`, that is not constant in the first factor
cannot take the same value at three points. (It is strictly log-concave.) -/
lemma no_three {ι : Type*} (s : Finset ι) (α β : ι → ℝ) {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hpos : ∀ i ∈ s, ∀ z ∈ Set.Icc a c, 0 < α i * z + β i)
    (h1 : a * ∏ i ∈ s, (α i * a + β i) = b * ∏ i ∈ s, (α i * b + β i))
    (h2 : c * ∏ i ∈ s, (α i * c + β i) = b * ∏ i ∈ s, (α i * b + β i)) : False := by
  have hac : a < c := hab.trans hbc
  have ma : a ∈ Set.Icc a c := ⟨le_rfl, hac.le⟩
  have mb : b ∈ Set.Icc a c := ⟨hab.le, hbc.le⟩
  have mc : c ∈ Set.Icc a c := ⟨hac.le, le_rfl⟩
  set l := (c - b) / (c - a) with hl
  set m := (b - a) / (c - a) with hm
  have hd : 0 < c - a := by linarith
  have l0 : 0 < l := div_pos (by linarith) hd
  have m0 : 0 < m := div_pos (by linarith) hd
  have lm : l + m = 1 := by rw [hl, hm]; field_simp; ring
  have hb : l * a + m * c = b := by rw [hl, hm]; field_simp; ring
  have e0 : l * Real.log a + m * Real.log c < Real.log b := by
    have := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 (ha.trans hac)) hac.ne l0 m0 lm
    simpa only [smul_eq_mul, hb] using this
  have ei : ∀ i ∈ s, l * Real.log (α i * a + β i) + m * Real.log (α i * c + β i) ≤
      Real.log (α i * b + β i) := by
    intro i hi
    have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (hpos i hi a ma))
      (Set.mem_Ioi.2 (hpos i hi c mc)) l0.le m0.le lm
    simp only [smul_eq_mul] at this
    have e : l * (α i * a + β i) + m * (α i * c + β i) = α i * b + β i := by
      rw [← hb]; linear_combination β i * lm
    rwa [e] at this
  have hlog : ∀ z ∈ Set.Icc a c, Real.log (z * ∏ i ∈ s, (α i * z + β i)) =
      Real.log z + ∑ i ∈ s, Real.log (α i * z + β i) := by
    intro z hz
    rw [Real.log_mul (by linarith [hz.1]) (prod_pos fun i hi => hpos i hi z hz).ne',
      Real.log_prod fun i hi => (hpos i hi z hz).ne']
  have k1 := congrArg Real.log h1
  have k2 := congrArg Real.log h2
  rw [hlog a ma, hlog b mb] at k1
  rw [hlog c mc, hlog b mb] at k2
  have := sum_le_sum ei
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at this
  have q : l * Real.log a + m * Real.log c + (l * ∑ i ∈ s, Real.log (α i * a + β i) +
      m * ∑ i ∈ s, Real.log (α i * c + β i)) = Real.log b + ∑ i ∈ s, Real.log (α i * b + β i) := by
    linear_combination l * k1 + m * k2 + (Real.log b + ∑ i ∈ s, Real.log (α i * b + β i)) * lm
  linarith

variable {n : ℕ} {Q y : ℕ → ℝ}

/-- What is used of an ordered solution. -/
structure Ord (n : ℕ) (Q y : ℕ → ℝ) : Prop where
  Q4 : ∀ i, 4 ≤ Q i
  one : y n = 1
  pos : ∀ i ≤ n, 0 < y i
  lt : ∀ i < n, y i < y (i + 1)
  id : PolyId n Q y

lemma Ord.mono (h : Ord n Q y) {i j : ℕ} (hij : i < j) (hj : j ≤ n) : y i < y j := by
  induction j, hij using Nat.le_induction with
  | base => exact h.lt i (by omega)
  | succ j hij ih => exact (ih (by omega)).trans (h.lt j (by omega))

lemma Ord.mono' (h : Ord n Q y) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : y i ≤ y j := by
  rcases hij.eq_or_lt with rfl | h'
  · exact le_rfl
  · exact (h.mono h' hj).le

lemma Ord.v_gt (h : Ord n Q y) {i : ℕ} (hi : i ≤ n) : 4 * y i ≤ Q i * y i :=
  mul_le_mul_of_nonneg_right (h.Q4 i) (h.pos i hi).le

lemma Ord.prod_pos (h : Ord n Q y) : 0 < ∏ i ∈ range n, y i :=
  Finset.prod_pos fun i hi => h.pos i (mem_range.1 hi).le

/-- The identity at `z = y k`. -/
lemma Ord.at_y (h : Ord n Q y) {k : ℕ} (hk : k ≤ n) :
    y k * ∏ i ∈ range n, (y k - Q i * y i) = (-1) ^ n * ∏ i ∈ range n, y i := by
  rw [h.id (y k), prod_eq_zero (mem_range.2 (Nat.lt_succ_of_le hk)) (sub_self _), zero_add]

lemma split_prod (f : ℕ → ℝ) {e m : ℕ} (hn : n = e + m) :
    ∏ i ∈ range n, f i = (-1) ^ m * ((∏ i ∈ range e, f i) * ∏ i ∈ range m, -f (e + i)) := by
  subst hn
  rw [prod_range_add, prod_neg, card_range]
  have : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  linear_combination (-(∏ i ∈ range e, f i) * ∏ i ∈ range m, f (e + i)) * this

lemma Ord.step1 (h : Ord n Q y) {e : ℕ} (he : Even e) (hen : e + 1 ≤ n)
    (hE : ∀ j < e, Q j * y j < y e) : y (e + 1) < Q e * y e := by
  obtain ⟨m, hm⟩ : ∃ m, n = (e + 1) + m := ⟨n - (e + 1), by omega⟩
  have h1 := h.at_y hen
  rw [split_prod _ hm, prod_range_succ] at h1
  have p1 : 0 < ∏ i ∈ range e, (y (e + 1) - Q i * y i) := Finset.prod_pos fun i hi => by
    have := hE i (mem_range.1 hi); have := h.lt e (by omega); linarith
  have p2 : 0 < ∏ i ∈ range m, -(y (e + 1) - Q (e + 1 + i) * y (e + 1 + i)) :=
    Finset.prod_pos fun i hi => by
      have hi := mem_range.1 hi
      have := h.v_gt (i := e + 1 + i) (by omega)
      have := h.mono' (i := e + 1) (j := e + 1 + i) (by omega) (by omega)
      have := h.pos (e + 1) hen
      linarith
  have s : (-1 : ℝ) ^ n = -(-1) ^ m := by
    rw [hm, pow_add, pow_succ, he.neg_one_pow]; ring
  have hm0 : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : y (e + 1) * ((∏ i ∈ range e, (y (e + 1) - Q i * y i)) * (Q e * y e - y (e + 1)) *
      ∏ i ∈ range m, -(y (e + 1) - Q (e + 1 + i) * y (e + 1 + i))) = ∏ i ∈ range n, y i := by
    rw [s] at h1
    apply mul_left_cancel₀ hm0
    linear_combination -h1
  by_contra hc
  have : (∏ i ∈ range e, (y (e + 1) - Q i * y i)) * (Q e * y e - y (e + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos p1.le (by linarith)
  have := mul_nonpos_of_nonpos_of_nonneg this p2.le
  have := mul_nonpos_of_nonneg_of_nonpos (h.pos _ hen).le this
  linarith [h.prod_pos]

lemma Ord.step2 (h : Ord n Q y) {e : ℕ} (he : Even e) (hen : e + 2 ≤ n)
    (hE : ∀ j < e, Q j * y j < y e) :
    Q e * y e < y (e + 2) ∧ Q (e + 1) * y (e + 1) < y (e + 2) := by
  obtain ⟨m, hm⟩ : ∃ m, n = (e + 2) + m := ⟨n - (e + 2), by omega⟩
  have h1 := h.at_y hen
  rw [split_prod _ hm, prod_range_succ, prod_range_succ] at h1
  have l1 := h.lt e (by omega)
  have l2 := h.lt (e + 1) (by omega)
  have p1 : 0 < ∏ i ∈ range e, (y (e + 2) - Q i * y i) := Finset.prod_pos fun i hi => by
    have := hE i (mem_range.1 hi); linarith
  have p2 : 0 < ∏ i ∈ range m, -(y (e + 2) - Q (e + 2 + i) * y (e + 2 + i)) :=
    Finset.prod_pos fun i hi => by
      have hi := mem_range.1 hi
      have := h.v_gt (i := e + 2 + i) (by omega)
      have := h.mono' (i := e + 2) (j := e + 2 + i) (by omega) (by omega)
      have := h.pos (e + 2) hen
      linarith
  have s : (-1 : ℝ) ^ n = (-1) ^ m := by
    rw [hm, pow_add, pow_add, he.neg_one_pow]; ring
  have hm0 : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (y (e + 2) * (∏ i ∈ range e, (y (e + 2) - Q i * y i)) *
      ∏ i ∈ range m, -(y (e + 2) - Q (e + 2 + i) * y (e + 2 + i))) *
      ((y (e + 2) - Q e * y e) * (y (e + 2) - Q (e + 1) * y (e + 1))) = ∏ i ∈ range n, y i := by
    rw [s] at h1
    apply mul_left_cancel₀ hm0
    linear_combination h1
  have h3 : 0 < (y (e + 2) - Q e * y e) * (y (e + 2) - Q (e + 1) * y (e + 1)) := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos (h.pos _ hen) p1) p2).le (not_lt.1 hc)
    linarith [h.prod_pos]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h3 with h4 | h4
  · exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  · exfalso
    -- the sign of the factor `i` on `[y e, y (e+2)]`
    set σ : ℕ → ℝ := fun i => if i < e then 1 else -1 with hσ
    have hval : ∀ z, z * ∏ i ∈ range n, (σ i * z + -(σ i * (Q i * y i))) =
        (∏ i ∈ range n, σ i) * (z * ∏ i ∈ range n, (z - Q i * y i)) := by
      intro z
      rw [mul_left_comm, ← prod_mul_distrib]
      congr 1; exact prod_congr rfl fun i _ => by ring
    refine no_three (range n) σ (fun i => -(σ i * (Q i * y i))) (h.pos e (by omega)) l1 l2 ?_ ?_ ?_
    · intro i hi z hz
      have hi := mem_range.1 hi
      by_cases hie : i < e
      · simp only [hσ, hie, if_true]; linarith [hE i hie, hz.1]
      · simp only [hσ, hie, if_false]
        rcases (by omega : i = e ∨ i = e + 1 ∨ e + 2 ≤ i) with rfl | rfl | hi2
        · linarith [h4.1, hz.2]
        · linarith [h4.2, hz.2]
        · have := h.v_gt (i := i) (by omega)
          have := h.mono' (i := e + 2) (j := i) (by omega) (by omega)
          have := h.pos (e + 2) hen
          linarith [hz.2]
    · simp only [hval, h.at_y (show e ≤ n by omega), h.at_y (show e + 1 ≤ n by omega)]
    · simp only [hval, h.at_y (show e + 2 ≤ n by omega), h.at_y (show e + 1 ≤ n by omega)]

lemma Ord.even (h : Ord n Q y) {e : ℕ} (he : Even e) (hen : e ≤ n) : ∀ j < e, Q j * y j < y e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    have hk := ih (by omega)
    have h2 := h.step2 (e := k + k) ⟨k, rfl⟩ (by omega) hk
    intro j hj
    rw [show k + 1 + (k + 1) = k + k + 2 by ring] at hj ⊢
    rcases (by omega : j < k + k ∨ j = k + k ∨ j = k + k + 1) with hj | rfl | rfl
    · exact (hk j hj).trans (h.mono (by omega) (by omega))
    · exact h2.1
    · exact h2.2

lemma Ord.low (h : Ord n Q y) {e : ℕ} (he : Even e) (hen : e + 1 ≤ n) : y (e + 1) < Q e * y e :=
  h.step1 he hen (h.even he (by omega))

/-- `|G|`, divided by `|C|`, is 1 at the roots. Here `e` is even, and `z` lies in the gap after `e + 1`. -/
def gap (n : ℕ) (y : ℕ → ℝ) (e : ℕ) (z : ℝ) : ℝ :=
  (∏ k ∈ range (e + 2), (z / y k - 1)) * ∏ k ∈ range (n - (e + 1)), (1 - z / y (e + 2 + k))

lemma Ord.gap_eq (h : Ord n Q y) {e : ℕ} (he : Even e) (hen : e + 1 ≤ n) (z : ℝ) :
    gap n y e z * ∏ i ∈ range n, y i = (-1) ^ (n + 1) * ∏ k ∈ range (n + 1), (z - y k) := by
  have e1 : ∏ i ∈ range n, y i = ∏ i ∈ range (n + 1), y i := by
    rw [prod_range_succ, h.one, mul_one]
  have hm : n + 1 = (e + 2) + (n - (e + 1)) := by omega
  rw [e1, split_prod (fun k => z - y k) hm, hm, prod_range_add, gap]
  have s : (-1 : ℝ) ^ (e + 2 + (n - (e + 1))) * (-1) ^ (n - (e + 1)) = 1 := by
    rw [pow_add, pow_add, he.neg_one_pow, mul_assoc, ← mul_pow]; simp
  have a1 : (∏ k ∈ range (e + 2), (z / y k - 1)) * ∏ k ∈ range (e + 2), y k =
      ∏ k ∈ range (e + 2), (z - y k) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have := (h.pos k (by have := mem_range.1 hk; omega)).ne'
    field_simp
  have a2 : (∏ k ∈ range (n - (e + 1)), (1 - z / y (e + 2 + k))) *
      ∏ k ∈ range (n - (e + 1)), y (e + 2 + k) =
      ∏ k ∈ range (n - (e + 1)), -(z - y (e + 2 + k)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have := (h.pos (e + 2 + k) (by have := mem_range.1 hk; omega)).ne'
    field_simp; ring
  rw [← a1, ← a2, ← mul_assoc ((-1 : ℝ) ^ (e + 2 + (n - (e + 1)))), s]; ring

lemma Ord.gap_id (h : Ord n Q y) {e : ℕ} (he : Even e) (hen : e + 1 ≤ n) (z : ℝ) :
    gap n y e z * ∏ i ∈ range n, y i =
      ∏ i ∈ range n, y i - (-1) ^ n * (z * ∏ i ∈ range n, (z - Q i * y i)) := by
  rw [h.gap_eq he hen, h.id z, pow_succ]
  have s : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination (∏ i ∈ range n, y i) * s

/-- At a root the value is 1. -/
lemma Ord.gap_root (h : Ord n Q y) {e : ℕ} (he : Even e) (hen : e + 1 ≤ n) {i : ℕ} (hi : i < n) :
    gap n y e (Q i * y i) = 1 := by
  have h1 := h.gap_id he hen (Q i * y i)
  rw [prod_eq_zero (f := fun j => Q i * y i - Q j * y j) (mem_range.2 hi) (sub_self _)] at h1
  exact mul_right_cancel₀ h.prod_pos.ne' (by linarith)

/-- Below both roots of the gap the value is smaller than 1. -/
lemma Ord.gap_lt (h : Ord n Q y) {e : ℕ} (he : Even e) (hen : e + 2 ≤ n) {z : ℝ}
    (hz : y (e + 1) < z) (hz1 : z < Q e * y e) (hz2 : z < Q (e + 1) * y (e + 1)) :
    gap n y e z < 1 := by
  have h1 := h.gap_id he (by omega) z
  obtain ⟨m, hm⟩ : ∃ m, n = e + m := ⟨n - e, by omega⟩
  have s : (-1 : ℝ) ^ n * (-1) ^ m = 1 := by
    rw [hm, pow_add, he.neg_one_pow, one_mul, ← mul_pow]; simp
  have l1 := h.lt e (by omega)
  have p0 := h.pos (e + 1) (by omega)
  have p1 : 0 < ∏ i ∈ range e, (z - Q i * y i) := Finset.prod_pos fun i hi => by
    have := h.even he (by omega) i (mem_range.1 hi); linarith
  have p2 : 0 < ∏ i ∈ range m, -(z - Q (e + i) * y (e + i)) :=
    Finset.prod_pos fun i hi => by
      have hi := mem_range.1 hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
      · simp only [add_zero]; linarith
      · linarith
      · have := h.v_gt (i := e + i) (by omega)
        have := h.mono' (i := e + 2) (j := e + i) (by omega) (by omega)
        have := (h.step2 he hen (h.even he (by omega))).1
        have := h.pos (e + 2) hen
        linarith
  rw [split_prod (fun i => z - Q i * y i) hm] at h1
  have h2 : gap n y e z * ∏ i ∈ range n, y i = ∏ i ∈ range n, y i -
      z * ((∏ i ∈ range e, (z - Q i * y i)) * ∏ i ∈ range m, -(z - Q (e + i) * y (e + i))) := by
    rw [h1]; linear_combination (-(z * ((∏ i ∈ range e, (z - Q i * y i)) *
      ∏ i ∈ range m, -(z - Q (e + i) * y (e + i))))) * s
  have h3 : 0 < z * ((∏ i ∈ range e, (z - Q i * y i)) *
      ∏ i ∈ range m, -(z - Q (e + i) * y (e + i))) := mul_pos (by linarith) (mul_pos p1 p2)
  by_contra hc
  nlinarith [h.prod_pos, mul_le_mul_of_nonneg_right (not_lt.1 hc) h.prod_pos.le]

/-! ## 4. Products along a chain of ratios -/

/-- `(1 - z) (1 - z s_i) (1 - z s_i s_(i+1)) …`, `M` factors. -/
def up (s : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | M + 1, i, z => (1 - z) * up s M (i + 1) (z * s i)

/-- `g(q s_(i-1)) g(q s_(i-1) s_(i-2)) … g(q s_(i-1) … s_0)` with `g(x) = x / (1 - x)`. -/
def dn (s : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | i + 1, q => (q * s i / (1 - q * s i)) * dn s i (q * s i)

lemma up_link (s y : ℕ → ℝ) (z : ℝ) (M : ℕ) : ∀ i, (∀ k, i ≤ k → k < i + M → 0 < y k) →
    (∀ k, i ≤ k → k + 1 < i + M → y k = s k * y (k + 1)) →
    up s M i (z / y i) = ∏ m ∈ range M, (1 - z / y (i + m)) := by
  induction M with
  | zero => intro i _ _; simp [up]
  | succ M ih =>
    intro i h1 h2
    rw [prod_range_succ', up, mul_comm, add_zero]
    congr 1
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [up]
    · have e : z / y i * s i = z / y (i + 1) := by
        have a1 := h1 i le_rfl (by omega)
        have a2 := h1 (i + 1) (by omega) (by omega)
        have a3 := h2 i le_rfl (by omega)
        rw [div_mul_eq_mul_div, div_eq_div_iff a1.ne' a2.ne', a3]; ring
      rw [e, ih (i + 1) (fun k a b => h1 k (by omega) (by omega))
        (fun k a b => h2 k (by omega) (by omega))]
      exact prod_congr rfl fun m _ => by rw [show i + 1 + m = i + (m + 1) by ring]

lemma up_nonneg_le (s : ℕ → ℝ) (M : ℕ) : ∀ i z, (∀ k, i ≤ k → 0 ≤ s k ∧ s k ≤ 0.2675) →
    0 ≤ z → z ≤ 1 → 0 ≤ up s M i z ∧ up s M i z ≤ 1 ∧ 1 - 1.3652 * z ≤ up s M i z := by
  induction M with
  | zero => intro i z _ h0 _; simp only [up]; exact ⟨by norm_num, le_rfl, by linarith⟩
  | succ M ih =>
    intro i z hs h0 h1
    obtain ⟨a, b⟩ := hs i le_rfl
    have c : z * s i ≤ 0.2675 * z := by nlinarith
    have c0 : 0 ≤ z * s i := mul_nonneg h0 a
    obtain ⟨u0, u1, u2⟩ := ih (i + 1) (z * s i) (fun k hk => hs k (by omega)) c0 (by linarith)
    simp only [up]
    refine ⟨mul_nonneg (by linarith) u0, by nlinarith, ?_⟩
    have : (1 - z) * (1 - 1.3652 * (0.2675 * z)) ≤ (1 - z) * up s M (i + 1) (z * s i) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

lemma up_low (s : ℕ → ℝ) (M i : ℕ) (z : ℝ) (hs : ∀ k, i ≤ k → 0 ≤ s k ∧ s k ≤ 0.2675)
    (h0 : 0 ≤ z) (h1 : z ≤ 1) : (1 - z) * (1 - 0.3652 * z) ≤ up s M i z := by
  cases M with
  | zero => simp only [up]; nlinarith
  | succ M =>
    obtain ⟨a, b⟩ := hs i le_rfl
    have c : z * s i ≤ 0.2675 * z := by nlinarith
    have c0 : 0 ≤ z * s i := mul_nonneg h0 a
    have := (up_nonneg_le s M (i + 1) (z * s i) (fun k hk => hs k (by omega)) c0 (by linarith)).2.2
    simp only [up]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-! ## 5. Every ordered solution is in the box -/

/-- The upper factors. -/
def upper (n : ℕ) (y : ℕ → ℝ) (i : ℕ) (z : ℝ) : ℝ := ∏ k ∈ range (n + 1 - i), (1 - z / y (i + k))

lemma upper_low {y : ℕ → ℝ} {i : ℕ} (hi : i ≤ n) (hpos : ∀ k ≤ n, 0 < y k)
    (hs : ∀ k, i ≤ k → k < n → y k ≤ 0.2675 * y (k + 1)) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ y i) :
    (1 - z / y i) * (1 - 0.3652 * (z / y i)) ≤ upper n y i z := by
  set s : ℕ → ℝ := fun k => if k < n then y k / y (k + 1) else 0 with hsd
  have h2 := up_link s y z (n + 1 - i) i (fun k _ hk => hpos k (by omega)) (fun k _ hk => by
    have : k < n := by omega
    simp only [hsd, this, if_true]
    have := (hpos (k + 1) (by omega)).ne'
    field_simp)
  rw [upper, ← h2]
  have p := hpos i hi
  refine up_low s _ i _ (fun k hk => ?_) (div_nonneg h0 p.le) ((div_le_one p).2 h1)
  by_cases hkn : k < n
  · simp only [hsd, hkn, if_true]
    have p1 := hpos k (by omega); have p2 := hpos (k + 1) (by omega)
    exact ⟨(div_pos p1 p2).le, (div_le_iff₀ p2).2 (hs k hk hkn)⟩
  · simp only [hsd, hkn, if_false]; norm_num

lemma upper_anti {y : ℕ → ℝ} {i : ℕ} (hpos : ∀ k ≤ n, 0 < y k) (hm : ∀ k, i ≤ k → k ≤ n → y i ≤ y k)
    {z z' : ℝ} (h1 : z ≤ z') (h2 : z' ≤ y i) : upper n y i z' ≤ upper n y i z := by
  refine prod_le_prod (fun k hk => ?_) (fun k hk => ?_)
  · have hk := mem_range.1 hk
    have := hm (i + k) (by omega) (by omega)
    have p := hpos (i + k) (by omega)
    have := (div_le_one p).2 (h2.trans this); linarith
  · have hk := mem_range.1 hk
    have p := hpos (i + k) (by omega)
    have := div_le_div_of_nonneg_right h1 p.le; linarith

lemma gap_split (y : ℕ → ℝ) {e : ℕ} (he : e + 2 ≤ n) (z : ℝ) :
    gap n y e z = (∏ k ∈ range e, (z / y k - 1)) * ((z / y e - 1) * (z / y (e + 1) - 1)) *
      upper n y (e + 2) z := by
  rw [gap, upper, prod_range_succ, prod_range_succ, show n + 1 - (e + 2) = n - (e + 1) by omega]
  ring

/-- The numerical part for the smallest index, below `0.75`. -/
lemma num1 {ρ t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 0.75) (ht : 1.8 ≤ t) (ht' : 4 * ρ ≤ t) :
    1 < 3 * (t - 1) * ((1 - ρ) * (1 - 0.3652 * ρ)) := by
  have p : 0 < (1 - ρ) * (1 - 0.3652 * ρ) := mul_pos (by linarith) (by linarith)
  rcases le_total ρ 0.45 with h | h
  · have : 3 * 0.8 * ((1 - ρ) * (1 - 0.3652 * ρ)) ≤ 3 * (t - 1) * ((1 - ρ) * (1 - 0.3652 * ρ)) :=
      mul_le_mul_of_nonneg_right (by linarith) p.le
    nlinarith
  · have : 3 * (4 * ρ - 1) * ((1 - ρ) * (1 - 0.3652 * ρ)) ≤
        3 * (t - 1) * ((1 - ρ) * (1 - 0.3652 * ρ)) :=
      mul_le_mul_of_nonneg_right (by linarith) p.le
    have q : (1 - ρ) * (1 - 0.3652 * ρ) ≥ (1 - ρ) * (1 - 0.3652 * 0.75) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have r : 3 * (4 * ρ - 1) * ((1 - ρ) * (1 - 0.3652 * 0.75)) ≤
        3 * (4 * ρ - 1) * ((1 - ρ) * (1 - 0.3652 * ρ)) :=
      mul_le_mul_of_nonneg_left q (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)]

lemma Ord.first (h : Ord n Q y) (hn : 2 ≤ n)
    (hs : ∀ k, 2 ≤ k → k < n → y k ≤ 0.2675 * y (k + 1)) : Q 0 * y 0 ≤ 1.8 * y 1 := by
  by_contra hc
  push Not at hc
  have pc := h.pos 0 (by omega)
  have pb := h.pos 1 (by omega)
  have pX := h.pos 2 hn
  have hcb := h.lt 0 (by omega)
  have vc := h.v_gt (i := 0) (by omega)
  have vb := h.v_gt (i := 1) (by omega)
  have st := h.step2 (e := 0) (by simp) hn (by simp)
  simp only [zero_add] at st hcb
  obtain ⟨v, hv1, hv2, hroot⟩ : ∃ v, v ≤ Q 0 * y 0 ∧ v ≤ Q 1 * y 1 ∧
      (v = Q 0 * y 0 ∨ v = Q 1 * y 1) :=
    ⟨min (Q 0 * y 0) (Q 1 * y 1), min_le_left _ _, min_le_right _ _, min_choice _ _⟩
  have g1 : gap n y 0 v = 1 := by
    rcases hroot with r | r <;> rw [r]
    · exact h.gap_root (by simp) (by omega) (by omega)
    · exact h.gap_root (by simp) (by omega) (by omega)
  have b1 : 1.8 * y 1 ≤ v := by rcases hroot with r | r <;> linarith
  have b2 : 4 * y 0 ≤ v := by rcases hroot with r | r <;> linarith
  have b3 : v < y 2 := by rcases hroot with r | r <;> linarith
  have b4 : 4 * y 1 < y 2 := by linarith
  have pv : 0 < v := by linarith
  have a1 : 4 ≤ v / y 0 := (le_div_iff₀ pc).2 b2
  have a2 : 1.8 ≤ v / y 1 := (le_div_iff₀ pb).2 b1
  have a3 : v / y 2 < 1 := (div_lt_one pX).2 b3
  have a0 : 0 < v / y 2 := div_pos pv pX
  have U1 := upper_low hn h.pos hs pv.le b3.le
  have pU : 0 < upper n y 2 v := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) U1
  have G : ∀ z, gap n y 0 z = (z / y 0 - 1) * (z / y 1 - 1) * upper n y 2 z := by
    intro z; rw [gap_split y (by omega)]; simp
  rw [G] at g1
  rcases le_or_gt v (0.75 * y 2) with hr | hr
  · have a4 : v / y 2 ≤ 0.75 := (div_le_iff₀ pX).2 hr
    have a5 : 4 * (v / y 2) ≤ v / y 1 := by
      rw [← mul_div_assoc, div_le_div_iff₀ pX pb]; nlinarith
    have N := num1 a0.le a4 a2 a5
    have : 3 * (v / y 1 - 1) * ((1 - v / y 2) * (1 - 0.3652 * (v / y 2))) ≤
        (v / y 0 - 1) * (v / y 1 - 1) * upper n y 2 v :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) U1
        (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
    linarith
  · have L := h.gap_lt (e := 0) (by simp) hn (z := 0.99 * v) (by simp only [zero_add]; linarith)
      (by linarith) (by simp only [zero_add]; linarith)
    rw [G] at L
    have a4 : 3 ≤ v / y 1 := (le_div_iff₀ pb).2 (by linarith)
    have t1 : (1 - 0.04 / 3) * (v / y 0 - 1) ≤ 0.99 * v / y 0 - 1 := by
      rw [mul_div_assoc]; linarith
    have t2 : (1 - 0.015) * (v / y 1 - 1) ≤ 0.99 * v / y 1 - 1 := by
      rw [mul_div_assoc]; linarith
    have t3 : 1.03 * upper n y 2 v ≤ upper n y 2 (0.99 * v) := by
      have W : ∀ z, upper n y 2 z = upper n y 3 z * (1 - z / y 2) := by
        intro z
        rw [upper, upper, show n + 1 - 2 = (n + 1 - 3) + 1 by omega, prod_range_succ']
        congr 1
        exact prod_congr rfl fun k _ => by rw [show 2 + (k + 1) = 3 + k by ring]
      rw [W, W]
      have w1 : 1.03 * (1 - v / y 2) ≤ 1 - 0.99 * v / y 2 := by
        rw [mul_div_assoc]
        have : 0.75 < v / y 2 := (lt_div_iff₀ pX).2 hr
        linarith
      have w0 : 0 < upper n y 3 v := by
        have := W v ▸ pU
        exact (mul_pos_iff_of_pos_right (by linarith)).1 this
      have w2 : upper n y 3 v ≤ upper n y 3 (0.99 * v) := by
        rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
        · simp [upper]
        · exact upper_anti h.pos (fun k a b => h.mono' a b) (by linarith)
            (b3.le.trans (h.lt 2 (by omega)).le)
      calc 1.03 * (upper n y 3 v * (1 - v / y 2)) = upper n y 3 v * (1.03 * (1 - v / y 2)) := by ring
        _ ≤ upper n y 3 (0.99 * v) * (1 - 0.99 * v / y 2) :=
          mul_le_mul w2 w1 (by nlinarith) (w0.le.trans w2)
    have t4 : ((1 - 0.04 / 3) * (v / y 0 - 1)) * ((1 - 0.015) * (v / y 1 - 1)) *
        (1.03 * upper n y 2 v) ≤
        (0.99 * v / y 0 - 1) * (0.99 * v / y 1 - 1) * upper n y 2 (0.99 * v) :=
      mul_le_mul (mul_le_mul t1 t2 (by nlinarith) (by nlinarith)) t3 (by positivity)
        (mul_nonneg (by nlinarith) (by nlinarith))
    have t5 : ((1 - 0.04 / 3) * (v / y 0 - 1)) * ((1 - 0.015) * (v / y 1 - 1)) *
        (1.03 * upper n y 2 v) = (1 - 0.04 / 3) * (1 - 0.015) * 1.03 := by
      linear_combination ((1 - 0.04 / 3) * (1 - 0.015) * 1.03) * g1
    rw [t5] at t4
    norm_num at t4
    linarith

lemma low_prod {e : ℕ} (he : 2 ≤ e) {K z : ℝ} (hK : 1 ≤ K)
    (hz : ∀ k < e, K + 1 ≤ z / y k) : K ^ 2 ≤ ∏ k ∈ range e, (z / y k - 1) := by
  calc K ^ 2 ≤ K ^ e := pow_le_pow_right₀ hK he
    _ = ∏ _k ∈ range e, K := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => by linarith) fun k hk => by
      linarith [hz k (mem_range.1 hk)]

lemma Ord.later (h : Ord n Q y) {e : ℕ} (he : Even e) (he2 : 2 ≤ e) (hen : e + 2 ≤ n)
    (hs : ∀ k, e + 2 ≤ k → k < n → y k ≤ 0.2675 * y (k + 1)) :
    Q e * y e ≤ 1.07 * y (e + 1) := by
  by_contra hc
  push Not at hc
  have pc := h.pos e (by omega)
  have pb := h.pos (e + 1) (by omega)
  have pX := h.pos (e + 2) hen
  have hcb := h.lt e (by omega)
  have vc := h.v_gt (i := e) (by omega)
  have vb := h.v_gt (i := e + 1) (by omega)
  have st := h.step2 he hen (h.even he (by omega))
  have hsm : ∀ k < e, 4 * y k < y e := fun k hk =>
    (h.v_gt (by omega)).trans_lt (h.even he (by omega) k hk)
  obtain ⟨v, hv1, hv2, hroot⟩ : ∃ v, v ≤ Q e * y e ∧ v ≤ Q (e + 1) * y (e + 1) ∧
      (v = Q e * y e ∨ v = Q (e + 1) * y (e + 1)) :=
    ⟨min (Q e * y e) (Q (e + 1) * y (e + 1)), min_le_left _ _, min_le_right _ _, min_choice _ _⟩
  have g1 : gap n y e v = 1 := by
    rcases hroot with r | r <;> rw [r]
    · exact h.gap_root he (by omega) (by omega)
    · exact h.gap_root he (by omega) (by omega)
  have b1 : 1.07 * y (e + 1) ≤ v := by rcases hroot with r | r <;> linarith
  have b2 : 4 * y e ≤ v := by rcases hroot with r | r <;> linarith
  have b3 : v < y (e + 2) := by rcases hroot with r | r <;> linarith
  have b4 : 4 * y (e + 1) < y (e + 2) := by linarith
  have pv : 0 < v := by linarith
  rcases le_or_gt v (0.9 * y (e + 2)) with hr | hr
  · have a1 : 4 ≤ v / y e := (le_div_iff₀ pc).2 b2
    have a2 : 1.07 ≤ v / y (e + 1) := (le_div_iff₀ pb).2 b1
    have a4 : v / y (e + 2) ≤ 0.9 := (div_le_iff₀ pX).2 hr
    have a0 : 0 < v / y (e + 2) := div_pos pv pX
    have U1 := upper_low hen h.pos hs pv.le b3.le
    have U2 : 0.06 ≤ upper n y (e + 2) v := by nlinarith
    have L := low_prod he2 (K := 15) (z := v) (by norm_num) (fun k hk => by
      have := hsm k hk
      exact (le_div_iff₀ (h.pos k (by omega))).2 (by linarith))
    rw [gap_split y hen] at g1
    have M1 : 3 * 0.07 ≤ (v / y e - 1) * (v / y (e + 1) - 1) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have M2 := mul_le_mul (mul_le_mul L M1 (by norm_num) (by linarith)) U2 (by norm_num)
      (mul_nonneg (by linarith) (by linarith))
    rw [g1] at M2; norm_num at M2
  · have LT := h.gap_lt he hen (z := y (e + 2) / 2) (by linarith) (by linarith) (by linarith)
    have a1 : 2 ≤ y (e + 2) / 2 / y e := (le_div_iff₀ pc).2 (by linarith)
    have a2 : 2 ≤ y (e + 2) / 2 / y (e + 1) := (le_div_iff₀ pb).2 (by linarith)
    have U1 := upper_low hen h.pos hs (z := y (e + 2) / 2) (by linarith) (by linarith)
    have a4 : y (e + 2) / 2 / y (e + 2) = 0.5 := by field_simp; norm_num
    rw [a4] at U1
    have U2 : 0.4 ≤ upper n y (e + 2) (y (e + 2) / 2) := by norm_num at U1 ⊢; linarith
    have L := low_prod he2 (K := 7) (z := y (e + 2) / 2) (by norm_num) (fun k hk => by
      have := hsm k hk
      exact (le_div_iff₀ (h.pos k (by omega))).2 (by linarith))
    rw [gap_split y hen] at LT
    have M1 : (1 : ℝ) * 1 ≤ (y (e + 2) / 2 / y e - 1) * (y (e + 2) / 2 / y (e + 1) - 1) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have M2 := mul_le_mul (mul_le_mul L M1 (by norm_num) (by linarith)) U2 (by norm_num)
      (mul_nonneg (by linarith) (by linarith))
    norm_num at M2; linarith

lemma Ord.top (h : Ord n Q y) {e : ℕ} (he : Even e) (hen : e + 1 = n) :
    Q e * y e ≤ if e = 0 then 1.8 else 1.07 := by
  have g1 := h.gap_root he hen.le (i := e) (by omega)
  have p := h.pos e (by omega)
  have l := h.low he hen.le
  have o : y (e + 1) = 1 := by rw [hen]; exact h.one
  have q := h.Q4 e
  rw [o] at l
  rw [gap, show n - (e + 1) = 0 by omega, prod_range_zero, mul_one, prod_range_succ,
    prod_range_succ, o, div_one, mul_div_assoc, div_self p.ne', mul_one] at g1
  split_ifs with h0
  · subst h0
    simp only [prod_range_zero, one_mul] at g1
    nlinarith
  · have he2 : 2 ≤ e := by obtain ⟨k, rfl⟩ := he; omega
    have L := low_prod he2 (K := 3) (y := y) (z := Q e * y e) (by norm_num) (fun k hk => by
      have := (h.v_gt (i := k) (by omega)).trans_lt (h.even he (by omega) k hk)
      exact (le_div_iff₀ (h.pos k (by omega))).2 (by nlinarith))
    have M1 := mul_le_mul L (show (3 : ℝ) ≤ Q e - 1 by linarith) (by norm_num) (by linarith)
    have M2 := mul_le_mul_of_nonneg_right M1 (show 0 ≤ Q e * y e - 1 by linarith)
    rw [g1] at M2; linarith

lemma Ord.odd (h : Ord n Q y) {i : ℕ} (hi : Odd i) (hin : i < n) : Q i * y i < y (i + 1) :=
  h.even (e := i + 1) (by simpa using hi.add_one) (by omega) i (by omega)

lemma Ord.ratio (h : Ord n Q y) : ∀ m i, n - i = m → 1 ≤ i → i < n → y i ≤ 0.2675 * y (i + 1) ∧
    (Even i → Q i * y i ≤ 1.07 * y (i + 1)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hm h1 hin
    have q := h.v_gt hin.le
    rcases Nat.even_or_odd i with he | ho
    · have he2 : 2 ≤ i := by obtain ⟨k, rfl⟩ := he; omega
      have : Q i * y i ≤ 1.07 * y (i + 1) := by
        rcases (by omega : i + 1 = n ∨ i + 2 ≤ n) with hn | hn
        · have := h.top he hn
          rw [if_neg (by omega)] at this
          rw [hn, h.one]; linarith
        · exact h.later he he2 hn fun k hk hkn => (ih (n - k) (by omega) k rfl (by omega) hkn).1
      exact ⟨by linarith, fun _ => this⟩
    · have := h.odd ho hin
      have p := h.pos (i + 1) (by omega)
      exact ⟨by linarith, fun he => absurd ho (Nat.not_odd_iff_even.2 he)⟩

lemma Ord.zero (h : Ord n Q y) (hn : 0 < n) : Q 0 * y 0 ≤ 1.8 * y 1 := by
  rcases (by omega : 0 + 1 = n ∨ 2 ≤ n) with h1 | h1
  · have := h.top (e := 0) (by simp) h1
    subst h1
    rw [h.one]; simpa using this
  · exact h.first h1 fun k hk hkn => (h.ratio _ k rfl (by omega) hkn).1

lemma Ord.odd_low (h : Ord n Q y) {e : ℕ} (he : Even e) (hin : e + 1 < n) :
    0.93 * y (e + 2) ≤ Q (e + 1) * y (e + 1) := by
  have g1 := h.gap_root he (by omega) hin
  have p := h.pos (e + 1) (by omega)
  have p0 := h.pos e (by omega)
  have pX := h.pos (e + 2) (by omega)
  have lt := h.odd (i := e + 1) he.add_one hin
  have q := h.Q4 (e + 1)
  have v4 := h.v_gt (i := e + 1) (by omega)
  have r : 4 * y e ≤ 1.8 * y (e + 1) := by
    refine (h.v_gt (by omega)).trans ?_
    rcases Nat.eq_zero_or_pos e with rfl | h0
    · exact h.zero (by omega)
    · have := (h.ratio _ e rfl h0 (by omega)).2 he
      linarith
  set v := Q (e + 1) * y (e + 1) with hv
  have pv : 0 < v := by linarith
  have U1 := upper_low (z := v) (show e + 2 ≤ n by omega) h.pos
    (fun k hk hkn => (h.ratio _ k rfl (by omega) hkn).1) pv.le lt.le
  rw [gap_split y (by omega)] at g1
  have P : 1 ≤ ∏ k ∈ range e, (v / y k - 1) := by
    calc (1 : ℝ) = ∏ _k ∈ range e, 1 := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) fun k hk => by
        have hk := mem_range.1 hk
        have a := h.pos k (by omega)
        have b := h.mono (i := k) (j := e + 1) (by omega) (by omega)
        have : 4 ≤ v / y k := (le_div_iff₀ a).2 (by linarith)
        linarith
  have a1 : 7.88 ≤ v / y e - 1 := by
    have : 8.88 ≤ v / y e := (le_div_iff₀ p0).2 (by linarith)
    linarith
  have a2 : 3 ≤ v / y (e + 1) - 1 := by
    have : 4 ≤ v / y (e + 1) := (le_div_iff₀ p).2 (by linarith)
    linarith
  set ρ := v / y (e + 2) with hρ
  have r1 : ρ < 1 := (div_lt_one pX).2 lt
  have r0 : 0 < ρ := div_pos pv pX
  have U2 : (1 - ρ) * 0.6348 ≤ upper n y (e + 2) v :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) U1
  have M1 : (7.88 : ℝ) * 3 ≤ (v / y e - 1) * (v / y (e + 1) - 1) :=
    mul_le_mul a1 a2 (by norm_num) (by linarith)
  have M2 := mul_le_mul (mul_le_mul P M1 (by norm_num) (by linarith)) U2
    (mul_nonneg (by linarith) (by norm_num)) (mul_nonneg (by linarith) (by linarith))
  rw [g1] at M2
  have : 0.93 ≤ ρ := by linarith
  exact (le_div_iff₀ pX).1 this

/-! ## 6. The explicit equations -/

lemma dn_link (s y : ℕ → ℝ) {v : ℝ} (hv : v ≠ 0) : ∀ i, (∀ k ≤ i, 0 < y k) →
    (∀ k < i, y k = s k * y (k + 1)) → dn s i (y i / v) = ∏ k ∈ range i, (v / y k - 1)⁻¹ := by
  intro i
  induction i with
  | zero => intro _ _; simp [dn]
  | succ i ih =>
    intro h1 h2
    have e : y (i + 1) / v * s i = y i / v := by rw [h2 i (by omega)]; ring
    rw [dn, e, ih (fun k hk => h1 k (by omega)) (fun k hk => h2 k (by omega)), prod_range_succ,
      mul_comm]
    congr 1
    have := (h1 i (by omega)).ne'
    by_cases hc : v = y i
    · rw [hc]; simp [this]
    · have : v - y i ≠ 0 := sub_ne_zero.2 hc
      field_simp

/-- The size of the shift of the root `i`, written with the ratios `s k = y k / y (k + 1)`. -/
def R (n : ℕ) (Q s : ℕ → ℝ) (i : ℕ) : ℝ :=
  (Q i - 1)⁻¹ * dn s i (Q i)⁻¹ / up s (n - (i + 1)) (i + 2) (Q i * s i * s (i + 1))

lemma link (hQ : ∀ i, 4 ≤ Q i) (s : ℕ → ℝ) (h1 : y n = 1) (hpos : ∀ k ≤ n, 0 < y k)
    (hs : ∀ k < n, y k = s k * y (k + 1)) {i : ℕ} (hi : i < n) (hne : ∀ k < i, Q i * y i ≠ y k)
    (hU : up s (n - (i + 1)) (i + 2) (Q i * s i * s (i + 1)) ≠ 0) :
    ∏ k ∈ range (n + 1), (Q i * y i - y k) + (-1) ^ n * ∏ k ∈ range n, y k = 0 ↔
      Q i * s i - 1 = (-1) ^ i * R n Q s i := by
  set v := Q i * y i with hv
  have pi := hpos i hi.le
  have pi1 := hpos (i + 1) (by omega)
  have q := hQ i
  have pv : 0 < v := mul_pos (by linarith) pi
  have hU' : up s (n - (i + 1)) (i + 2) (Q i * s i * s (i + 1)) =
      ∏ k ∈ range (n - (i + 1)), (1 - v / y (i + 2 + k)) := by
    rw [← up_link s y v (n - (i + 1)) (i + 2) (fun k _ hk => hpos k (by omega))
      (fun k _ hk => hs k (by omega))]
    rcases Nat.eq_zero_or_pos (n - (i + 1)) with h0 | h0
    · rw [h0]; simp [up]
    · congr 1
      have a := hs i hi
      have b := hs (i + 1) (by omega)
      have := (hpos (i + 2) (by omega)).ne'
      rw [hv, a, b]; field_simp
  have hD : dn s i (Q i)⁻¹ = (∏ k ∈ range i, (v / y k - 1))⁻¹ := by
    have := dn_link s y pv.ne' i (fun k hk => hpos k (by omega)) (fun k hk => hs k (by omega))
    rw [← prod_inv_distrib, ← this]; congr 1; rw [hv]; field_simp
  rw [R, hD, hU']
  rw [hU'] at hU
  set U := ∏ k ∈ range (n - (i + 1)), (1 - v / y (i + 2 + k)) with hUd
  set D := ∏ k ∈ range i, (v / y k - 1) with hDd
  have D0 : D ≠ 0 := prod_ne_zero_iff.2 fun k hk => by
    have hk := mem_range.1 hk
    have a := (hpos k (by omega)).ne'
    intro h; apply hne k hk
    have : v / y k = 1 := by linarith
    exact (div_eq_one_iff_eq a).1 this
  have e1 : ∏ i ∈ range n, y i = ∏ i ∈ range (n + 1), y i := by rw [prod_range_succ, h1, mul_one]
  have hm : n + 1 = (i + 2) + (n - (i + 1)) := by omega
  have a1 : D * ∏ k ∈ range i, y k = ∏ k ∈ range i, (v - y k) := by
    rw [hDd, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have := (hpos k (by have := mem_range.1 hk; omega)).ne'
    field_simp
  have a2 : U * ∏ k ∈ range (n - (i + 1)), y (i + 2 + k) =
      ∏ k ∈ range (n - (i + 1)), -(v - y (i + 2 + k)) := by
    rw [hUd, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have := (hpos (i + 2 + k) (by have := mem_range.1 hk; omega)).ne'
    field_simp; ring
  have sg : (-1 : ℝ) ^ n = -((-1) ^ (n - (i + 1)) * (-1) ^ i) := by
    rw [← pow_add, show n = (n - (i + 1) + i) + 1 by omega, pow_succ]
    simp
  have s2 : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  have key : ∏ k ∈ range (n + 1), (v - y k) + (-1) ^ n * ∏ k ∈ range n, y k =
      ((-1) ^ (n - (i + 1)) * ∏ k ∈ range n, y k) *
        ((Q i * s i - 1) * ((Q i - 1) * D * U) - (-1) ^ i) := by
    have c1 : ∀ f : ℕ → ℝ, ∏ k ∈ range (i + 2), f k = (∏ k ∈ range i, f k) * f i * f (i + 1) :=
      fun f => by rw [prod_range_succ, prod_range_succ]
    have t0 : v = Q i * s i * y (i + 1) := by rw [hv, hs i hi]; ring
    have t1 : v - y (i + 1) = (Q i * s i - 1) * y (i + 1) := by rw [t0]; ring
    have t2 : v - y i = (Q i - 1) * y i := by rw [hv]; ring
    have c2 : ∏ k ∈ range (n + 1), y k =
        (∏ k ∈ range (i + 2), y k) * ∏ k ∈ range (n - (i + 1)), y (i + 2 + k) := by
      conv_lhs => rw [hm]
      exact prod_range_add _ (i + 2) _
    rw [split_prod (fun k => v - y k) hm, sg, e1, c2, c1, c1, ← a1, ← a2, t1, t2]
    ring
  rw [key, mul_eq_zero, or_iff_right (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (prod_ne_zero_iff.2 fun k hk => (hpos k (mem_range.1 hk).le).ne'))]
  have q1 : Q i - 1 ≠ 0 := by linarith
  constructor
  · intro h; field_simp; linear_combination h
  · intro h; rw [h]; field_simp; ring

/-! ## 7. The contraction -/

lemma up_lip {s s' : ℕ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (M : ℕ) : ∀ i z z' ζ d,
    (∀ k, i ≤ k → 0 ≤ s k ∧ s k ≤ 0.2675) → (∀ k, i ≤ k → 0 ≤ s' k ∧ s' k ≤ 0.2675) →
    (∀ k, i ≤ k → |s k - s' k| ≤ κ) → 0 ≤ z → 0 ≤ z' → z ≤ ζ → z' ≤ ζ → ζ ≤ 1 → |z - z'| ≤ d →
    |up s M i z - up s' M i z'| ≤ 1.3652 * d + 1.87 * (ζ * κ) := by
  induction M with
  | zero =>
    intro i z z' ζ d _ _ _ h1 _ h3 _ _ h6
    have : 0 ≤ d := (abs_nonneg _).trans h6
    have : 0 ≤ ζ := h1.trans h3
    simp only [up, sub_self, abs_zero]; positivity
  | succ M ih =>
    intro i z z' ζ d hs hs' hss h1 h2 h3 h4 h5 h6
    obtain ⟨a, b⟩ := hs i le_rfl
    obtain ⟨a', b'⟩ := hs' i le_rfl
    have hd : 0 ≤ d := (abs_nonneg _).trans h6
    have hζ : 0 ≤ ζ := h1.trans h3
    have D : |z * s i - z' * s' i| ≤ 0.2675 * d + ζ * κ := by
      have e : z * s i - z' * s' i = s i * (z - z') + z' * (s i - s' i) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg a, abs_of_nonneg h2]
      exact add_le_add (mul_le_mul b h6 (abs_nonneg _) (by norm_num))
        (mul_le_mul h4 (hss i le_rfl) (abs_nonneg _) hζ)
    have L := ih (i + 1) (z * s i) (z' * s' i) (0.2675 * ζ) _ (fun k hk => hs k (by omega))
      (fun k hk => hs' k (by omega)) (fun k hk => hss k (by omega)) (mul_nonneg h1 a)
      (mul_nonneg h2 a') (by nlinarith) (by nlinarith) (by linarith) D
    obtain ⟨u0, u1, -⟩ := up_nonneg_le s' M (i + 1) (z' * s' i) (fun k hk => hs' k (by omega))
      (mul_nonneg h2 a') (by nlinarith)
    simp only [up]
    have e : (1 - z) * up s M (i + 1) (z * s i) - (1 - z') * up s' M (i + 1) (z' * s' i) =
        (1 - z) * (up s M (i + 1) (z * s i) - up s' M (i + 1) (z' * s' i)) -
          (z - z') * up s' M (i + 1) (z' * s' i) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg u0, abs_of_nonneg (show 0 ≤ 1 - z by linarith)]
    have k1 := mul_le_mul (show 1 - z ≤ 1 by linarith) L (abs_nonneg _) zero_le_one
    have k2 := mul_le_mul h6 u1 u0 hd
    have := mul_nonneg hζ hκ
    linarith

lemma g_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 0.1125) : 0 ≤ x / (1 - x) ∧ x / (1 - x) ≤ 0.1268 :=
  ⟨div_nonneg h0 (by linarith), (div_le_iff₀ (by linarith)).2 (by linarith)⟩

lemma g_lip {x x' : ℝ} (h1 : x ≤ 0.1125) (h1' : x' ≤ 0.1125) :
    |x / (1 - x) - x' / (1 - x')| ≤ 1.27 * |x - x'| := by
  have a : 0 < 1 - x := by linarith
  have a' : 0 < 1 - x' := by linarith
  have e : x / (1 - x) - x' / (1 - x') = (x - x') / ((1 - x) * (1 - x')) := by field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos a a'), div_le_iff₀ (mul_pos a a')]
  have : 1 ≤ 1.27 * ((1 - x) * (1 - x')) := by nlinarith
  nlinarith [abs_nonneg (x - x')]

lemma dn_bounds {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 0.45) : ∀ i q, 0 ≤ q → q ≤ 0.25 →
    0 ≤ dn s i q ∧ dn s i q ≤ 1 ∧ (1 ≤ i → dn s i q ≤ 0.1268) := by
  intro i
  induction i with
  | zero => intro q _ _; simp [dn]
  | succ i ih =>
    intro q h0 h1
    obtain ⟨a, b⟩ := hs i
    have c0 : 0 ≤ q * s i := mul_nonneg h0 a
    have c1 : q * s i ≤ 0.1125 := by nlinarith
    obtain ⟨g0, g1⟩ := g_bounds c0 c1
    obtain ⟨d0, d1, -⟩ := ih (q * s i) c0 (by linarith)
    simp only [dn]
    have : q * s i / (1 - q * s i) * dn s i (q * s i) ≤ 0.1268 := by nlinarith
    exact ⟨mul_nonneg g0 d0, by linarith, fun _ => this⟩

lemma dn_lip {s s' : ℕ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 0.45)
    (hs' : ∀ k, 0 ≤ s' k ∧ s' k ≤ 0.45) (hss : ∀ k, |s k - s' k| ≤ κ) : ∀ i q q' ζ d,
    0 ≤ q → 0 ≤ q' → q ≤ ζ → q' ≤ ζ → ζ ≤ 0.25 → |q - q'| ≤ d →
    |dn s i q - dn s' i q'| ≤ 1.04 * d + 4.21 * (ζ * κ) := by
  intro i
  induction i with
  | zero =>
    intro q q' ζ d h1 _ h3 _ _ h6
    have : 0 ≤ d := (abs_nonneg _).trans h6
    have : 0 ≤ ζ := h1.trans h3
    simp only [dn, sub_self, abs_zero]; positivity
  | succ i ih =>
    intro q q' ζ d h1 h2 h3 h4 h5 h6
    obtain ⟨a, b⟩ := hs i
    obtain ⟨a', b'⟩ := hs' i
    have hd : 0 ≤ d := (abs_nonneg _).trans h6
    have hζ : 0 ≤ ζ := h1.trans h3
    have D : |q * s i - q' * s' i| ≤ 0.45 * d + ζ * κ := by
      have e : q * s i - q' * s' i = s i * (q - q') + q' * (s i - s' i) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg a, abs_of_nonneg h2]
      exact add_le_add (mul_le_mul b h6 (abs_nonneg _) (by norm_num))
        (mul_le_mul h4 (hss i) (abs_nonneg _) hζ)
    have p := mul_nonneg h1 a
    have p' := mul_nonneg h2 a'
    have l : q * s i ≤ 0.45 * ζ := by nlinarith
    have l' : q' * s' i ≤ 0.45 * ζ := by nlinarith
    have L := ih (q * s i) (q' * s' i) (0.45 * ζ) _ p p' l l' (by linarith) D
    obtain ⟨g0, g1⟩ := g_bounds p (by linarith)
    have G := (g_lip (x := q * s i) (x' := q' * s' i) (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_left D (by norm_num))
    obtain ⟨d0, d1, -⟩ := dn_bounds hs' i (q' * s' i) p' (by linarith)
    simp only [dn]
    set g := q * s i / (1 - q * s i)
    set g' := q' * s' i / (1 - q' * s' i)
    have e : g * dn s i (q * s i) - g' * dn s' i (q' * s' i) =
        g * (dn s i (q * s i) - dn s' i (q' * s' i)) + (g - g') * dn s' i (q' * s' i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg g0, abs_of_nonneg d0]
    have k1 := mul_le_mul (show g ≤ 1 by linarith) L (abs_nonneg _) zero_le_one
    have k2 := mul_le_mul G d1 d0 (by positivity)
    have := mul_nonneg hζ hκ
    linarith

/-- The bounds that define the box. -/
structure Box (Q s : ℕ → ℝ) : Prop where
  zero : 1 ≤ Q 0 * s 0 ∧ Q 0 * s 0 ≤ 1.8
  succ : ∀ k, 1 ≤ k → 0.93 ≤ Q k * s k ∧ Q k * s k ≤ 1.07

variable {s s' : ℕ → ℝ}

lemma Box.s0 (hQ : ∀ i, 4 ≤ Q i) (h : Box Q s) : 0 < s 0 ∧ s 0 ≤ 0.45 := by
  have := h.zero; have := hQ 0
  have p : 0 < s 0 := by by_contra hc; nlinarith
  exact ⟨p, by nlinarith⟩

lemma Box.s1 (hQ : ∀ i, 4 ≤ Q i) (h : Box Q s) {k : ℕ} (hk : 1 ≤ k) : 0 < s k ∧ s k ≤ 0.2675 := by
  have := h.succ k hk; have := hQ k
  have p : 0 < s k := by by_contra hc; nlinarith
  exact ⟨p, by nlinarith⟩

lemma Box.sk (hQ : ∀ i, 4 ≤ Q i) (h : Box Q s) (k : ℕ) : 0 < s k ∧ s k ≤ 0.45 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h.s0 hQ
  · exact ⟨(h.s1 hQ hk).1, (h.s1 hQ hk).2.trans (by norm_num)⟩

/-- The argument of `up` in the row 0. -/
lemma Box.U0 (hQ : ∀ i, 4 ≤ Q i) (h : Box Q s) (M : ℕ) :
    0 ≤ Q 0 * s 0 * s 1 ∧ Q 0 * s 0 * s 1 ≤ 0.4815 ∧ 0.4273 ≤ up s M 2 (Q 0 * s 0 * s 1) := by
  obtain ⟨a, b⟩ := h.zero
  obtain ⟨c, d⟩ := h.s1 hQ (k := 1) le_rfl
  have z0 : 0 ≤ Q 0 * s 0 * s 1 := mul_nonneg (by linarith) c.le
  have z1 : Q 0 * s 0 * s 1 ≤ 0.4815 := by nlinarith
  refine ⟨z0, z1, le_trans ?_ (up_low s M 2 _ (fun k hk => ?_) z0 (by linarith))⟩
  · nlinarith
  · have := h.s1 hQ (k := k) (by omega); exact ⟨this.1.le, this.2⟩

lemma Box.U1 (hQ : ∀ i, 4 ≤ Q i) (h : Box Q s) (M : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    0 ≤ Q i * s i * s (i + 1) ∧ Q i * s i * s (i + 1) ≤ 0.2863 ∧
      0.609 ≤ up s M (i + 2) (Q i * s i * s (i + 1)) := by
  obtain ⟨a, b⟩ := h.succ i hi
  obtain ⟨c, d⟩ := h.s1 hQ (k := i + 1) (by omega)
  have z0 : 0 ≤ Q i * s i * s (i + 1) := mul_nonneg (by linarith) c.le
  have z1 : Q i * s i * s (i + 1) ≤ 0.2863 := by nlinarith
  refine ⟨z0, z1, le_trans ?_ (up_nonneg_le s M (i + 2) _ (fun k hk => ?_) z0 (by linarith)).2.2⟩
  · linarith
  · have := h.s1 hQ (k := k) (by omega); exact ⟨this.1.le, this.2⟩

lemma invQ (hQ : ∀ i, 4 ≤ Q i) (i : ℕ) : 0 < (Q i)⁻¹ ∧ (Q i)⁻¹ ≤ 0.25 ∧ 0 < (Q i - 1)⁻¹ ∧
    (Q i - 1)⁻¹ ≤ 1 / 3 := by
  have := hQ i
  refine ⟨by positivity, ?_, inv_pos.2 (by linarith), ?_⟩
  · rw [show (0.25 : ℝ) = 4⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) this
  · rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)

lemma Box.R0 (hQ : ∀ i, 4 ≤ Q i) (h : Box Q s) : 0 ≤ R n Q s 0 ∧ R n Q s 0 ≤ 0.8 := by
  obtain ⟨-, -, u⟩ := h.U0 hQ (n - (0 + 1))
  obtain ⟨-, -, q0, q1⟩ := invQ hQ 0
  rw [R]; simp only [dn, mul_one, zero_add] at u ⊢
  exact ⟨div_nonneg q0.le (by linarith), (div_le_iff₀ (by linarith)).2 (by linarith)⟩

lemma Box.R1 (hQ : ∀ i, 4 ≤ Q i) (h : Box Q s) {i : ℕ} (hi : 1 ≤ i) :
    0 ≤ R n Q s i ∧ R n Q s i ≤ 0.07 := by
  obtain ⟨-, -, u⟩ := h.U1 hQ (n - (i + 1)) hi
  obtain ⟨p0, p1, q0, q1⟩ := invQ hQ i
  obtain ⟨d0, -, d1⟩ := dn_bounds (fun k => ⟨(h.sk hQ k).1.le, (h.sk hQ k).2⟩) i (Q i)⁻¹ p0.le p1
  have d1 := d1 hi
  rw [R]
  refine ⟨div_nonneg (mul_nonneg q0.le d0) (by linarith), (div_le_iff₀ (by linarith)).2 ?_⟩
  have := mul_le_mul q1 d1 d0 (by norm_num)
  linarith

/-- Closeness of two points of the box. -/
structure Near (Q s s' : ℕ → ℝ) (δ : ℝ) : Prop where
  zero : |Q 0 * s 0 - Q 0 * s' 0| ≤ 0.8 * δ
  succ : ∀ k, 1 ≤ k → |Q k * s k - Q k * s' k| ≤ 0.07 * δ

variable {δ : ℝ}

lemma Near.s0 (hQ : ∀ i, 4 ≤ Q i) (h : Near Q s s' δ) : |s 0 - s' 0| ≤ 0.2 * δ := by
  have a := h.zero; have b := hQ 0
  rw [← mul_sub, abs_mul, abs_of_pos (show 0 < Q 0 by linarith)] at a
  nlinarith [abs_nonneg (s 0 - s' 0)]

lemma Near.s1 (hQ : ∀ i, 4 ≤ Q i) (h : Near Q s s' δ) {k : ℕ} (hk : 1 ≤ k) :
    |s k - s' k| ≤ 0.0175 * δ := by
  have a := h.succ k hk; have b := hQ k
  rw [← mul_sub, abs_mul, abs_of_pos (show 0 < Q k by linarith)] at a
  nlinarith [abs_nonneg (s k - s' k)]

lemma prod_lip {a a' b b' A B d e : ℝ} (ha : 0 ≤ a) (hA : a ≤ A) (hb : 0 ≤ b') (hB : b' ≤ B)
    (h1 : |a - a'| ≤ d) (h2 : |b - b'| ≤ e) : |a * b - a' * b'| ≤ A * e + B * d := by
  have : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul hA h2 (abs_nonneg _) (ha.trans hA))
    (mul_le_mul hB h1 (abs_nonneg _) (hb.trans hB))

lemma R0_lip (hQ : ∀ i, 4 ≤ Q i) (h : Box Q s) (h' : Box Q s') (hn : Near Q s s' δ) :
    |R n Q s 0 - R n Q s' 0| ≤ 0.8 * (0.9 * δ) := by
  have hδ : 0 ≤ δ := by have := (abs_nonneg _).trans hn.zero; linarith
  obtain ⟨z0, z1, u⟩ := h.U0 hQ (n - 1)
  obtain ⟨z0', z1', u'⟩ := h'.U0 hQ (n - 1)
  obtain ⟨-, -, q0, q1⟩ := invQ hQ 0
  have c := h'.s1 hQ (k := 1) le_rfl
  have L := up_lip (s := s) (s' := s') (κ := 0.0175 * δ) (by positivity) (n - 1) 2 _ _ 0.4815 _
    (fun k hk => ⟨(h.s1 hQ (by omega)).1.le, (h.s1 hQ (by omega)).2⟩)
    (fun k hk => ⟨(h'.s1 hQ (by omega)).1.le, (h'.s1 hQ (by omega)).2⟩)
    (fun k hk => hn.s1 hQ (by omega)) z0 z0' z1 z1' (by norm_num)
    (prod_lip (by linarith [h.zero.1]) h.zero.2 c.1.le c.2 hn.zero (hn.s1 hQ le_rfl))
  rw [R, R]; simp only [dn, mul_one, zero_add]
  set u1 := up s (n - 1) 2 (Q 0 * s 0 * s 1)
  set u2 := up s' (n - 1) 2 (Q 0 * s' 0 * s' 1)
  have p1 : 0 < u1 := by linarith
  have p2 : 0 < u2 := by linarith
  have e : (Q 0 - 1)⁻¹ / u1 - (Q 0 - 1)⁻¹ / u2 = -((Q 0 - 1)⁻¹ * (u1 - u2)) / (u1 * u2) := by
    field_simp; ring
  rw [e, abs_div, abs_neg, abs_mul, abs_of_pos q0, abs_of_pos (mul_pos p1 p2),
    div_le_iff₀ (mul_pos p1 p2)]
  have m : 0.4273 * 0.4273 ≤ u1 * u2 := mul_le_mul u u' (by norm_num) p1.le
  have m2 := mul_le_mul q1 L (abs_nonneg _) (by norm_num)
  have m3 := mul_le_mul_of_nonneg_left m (show 0 ≤ 0.8 * (0.9 * δ) by positivity)
  linarith

lemma dn_row (hQ : ∀ i, 4 ≤ Q i) (h : Box Q s) (h' : Box Q s') (hn : Near Q s s' δ) {i : ℕ}
    (hi : 1 ≤ i) : |dn s i (Q i)⁻¹ - dn s' i (Q i)⁻¹| ≤ 0.0635 * δ := by
  have hδ : 0 ≤ δ := by have := (abs_nonneg _).trans hn.zero; linarith
  obtain ⟨p0, p1, -, -⟩ := invQ hQ i
  have hs := fun k => (⟨(h.sk hQ k).1.le, (h.sk hQ k).2⟩ : 0 ≤ s k ∧ s k ≤ 0.45)
  have hs' := fun k => (⟨(h'.sk hQ k).1.le, (h'.sk hQ k).2⟩ : 0 ≤ s' k ∧ s' k ≤ 0.45)
  have hss : ∀ k, |s k - s' k| ≤ 0.2 * δ := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hn.s0 hQ
    · exact (hn.s1 hQ hk).trans (by linarith)
  have D : ∀ k, |(Q i)⁻¹ * s k - (Q i)⁻¹ * s' k| ≤ 0.25 * |s k - s' k| := fun k => by
    rw [← mul_sub, abs_mul, abs_of_pos p0]
    exact mul_le_mul_of_nonneg_right p1 (abs_nonneg _)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have B : ∀ t, 0 ≤ t → t ≤ 0.45 → (Q (j + 1))⁻¹ * t ≤ 0.25 * t := fun t ht _ =>
    mul_le_mul_of_nonneg_right p1 ht
  simp only [dn]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [dn, mul_one]
    refine (g_lip ?_ ?_).trans ?_
    · linarith [B _ (hs 0).1 (hs 0).2, (hs 0).2]
    · linarith [B _ (hs' 0).1 (hs' 0).2, (hs' 0).2]
    · linarith [D 0, hn.s0 hQ]
  · have b1 := h.s1 hQ hj
    have b1' := h'.s1 hQ hj
    have c1 := B _ (hs j).1 (hs j).2
    have c1' := B _ (hs' j).1 (hs' j).2
    have e1 := (D j).trans (mul_le_mul_of_nonneg_left (hn.s1 hQ hj) (by norm_num))
    have L := dn_lip (κ := 0.2 * δ) (by positivity) hs hs' hss j ((Q (j + 1))⁻¹ * s j)
      ((Q (j + 1))⁻¹ * s' j) 0.066875 _ (mul_nonneg p0.le b1.1.le) (mul_nonneg p0.le b1'.1.le)
      (by linarith) (by linarith) (by norm_num) e1
    obtain ⟨d0, d1, -⟩ := dn_bounds hs' j ((Q (j + 1))⁻¹ * s' j) (mul_nonneg p0.le b1'.1.le)
      (by linarith)
    obtain ⟨g0, g1⟩ := g_bounds (mul_nonneg p0.le b1.1.le) (by linarith)
    have G := g_lip (x := (Q (j + 1))⁻¹ * s j) (x' := (Q (j + 1))⁻¹ * s' j) (by linarith)
      (by linarith)
    refine (prod_lip g0 g1 d0 d1 G L).trans ?_
    linarith

lemma R1_lip (hQ : ∀ i, 4 ≤ Q i) (h : Box Q s) (h' : Box Q s') (hn : Near Q s s' δ) {i : ℕ}
    (hi : 1 ≤ i) : |R n Q s i - R n Q s' i| ≤ 0.07 * (0.9 * δ) := by
  have hδ : 0 ≤ δ := by have := (abs_nonneg _).trans hn.zero; linarith
  obtain ⟨z0, z1, u⟩ := h.U1 hQ (n - (i + 1)) hi
  obtain ⟨z0', z1', u'⟩ := h'.U1 hQ (n - (i + 1)) hi
  obtain ⟨p0, p1, q0, q1⟩ := invQ hQ i
  have c := h'.s1 hQ (k := i + 1) (by omega)
  have L := up_lip (s := s) (s' := s') (κ := 0.0175 * δ) (by positivity) (n - (i + 1)) (i + 2) _ _
    0.2863 _ (fun k hk => ⟨(h.s1 hQ (by omega)).1.le, (h.s1 hQ (by omega)).2⟩)
    (fun k hk => ⟨(h'.s1 hQ (by omega)).1.le, (h'.s1 hQ (by omega)).2⟩)
    (fun k hk => hn.s1 hQ (by omega)) z0 z0' z1 z1' (by norm_num)
    (prod_lip (by linarith [(h.succ i hi).1]) (h.succ i hi).2 c.1.le c.2 (hn.succ i hi)
      (hn.s1 hQ (by omega)))
  have D := dn_row hQ h h' hn hi
  obtain ⟨d0, -, d1⟩ := dn_bounds (fun k => ⟨(h'.sk hQ k).1.le, (h'.sk hQ k).2⟩) i (Q i)⁻¹ p0.le p1
  have d1 := d1 hi
  have uu := (up_nonneg_le s' (n - (i + 1)) (i + 2) _
    (fun k hk => ⟨(h'.s1 hQ (by omega)).1.le, (h'.s1 hQ (by omega)).2⟩) z0' (by linarith)).2.1
  rw [R, R]
  set u1 := up s (n - (i + 1)) (i + 2) (Q i * s i * s (i + 1))
  set u2 := up s' (n - (i + 1)) (i + 2) (Q i * s' i * s' (i + 1))
  set D1 := dn s i (Q i)⁻¹
  set D2 := dn s' i (Q i)⁻¹
  have p1 : 0 < u1 := by linarith
  have p2 : 0 < u2 := by linarith
  have e : (Q i - 1)⁻¹ * D1 / u1 - (Q i - 1)⁻¹ * D2 / u2 =
      (Q i - 1)⁻¹ * ((D1 - D2) / u1 - D2 * (u1 - u2) / (u1 * u2)) := by
    field_simp; ring
  rw [e, abs_mul, abs_of_pos q0]
  have m : 0.609 * 0.609 ≤ u1 * u2 := mul_le_mul u u' (by norm_num) p1.le
  have t1 : |(D1 - D2) / u1| ≤ 0.1043 * δ := by
    rw [abs_div, abs_of_pos p1, div_le_iff₀ p1]
    nlinarith
  have t2 : |D2 * (u1 - u2) / (u1 * u2)| ≤ 0.03 * δ := by
    rw [abs_div, abs_mul, abs_of_nonneg (show 0 ≤ D2 from d0), abs_of_pos (mul_pos p1 p2), div_le_iff₀ (mul_pos p1 p2)]
    have m2 := mul_le_mul d1 L (abs_nonneg _) (by norm_num)
    have m3 := mul_le_mul_of_nonneg_left m (show 0 ≤ 0.03 * δ by positivity)
    linarith
  have t3 := (abs_sub _ _).trans (add_le_add t1 t2)
  have := mul_le_mul q1 t3 (abs_nonneg _) (by norm_num)
  linarith

/-! ## 8. Existence and uniqueness for the system -/

/-- The size of the box in the direction `k`. -/
def bb (k : ℕ) : ℝ := if k = 0 then 0.8 else 0.07

lemma bb_pos (k : ℕ) : 0 < bb k := by unfold bb; split_ifs <;> norm_num

/-- A vector with `n` entries, continued by 0. -/
def ext0 (r : Fin n → ℝ) (k : ℕ) : ℝ := if h : k < n then r ⟨k, h⟩ else 0

/-- The ratios that belong to the coordinates `r` of a point of the box. -/
def sOf (Q : ℕ → ℝ) (r : Fin n → ℝ) (k : ℕ) : ℝ := (1 + (-1) ^ k * (bb k * ext0 r k)) / Q k

lemma mul_sOf (hQ : ∀ i, 4 ≤ Q i) (r : Fin n → ℝ) (k : ℕ) :
    Q k * sOf Q r k = 1 + (-1) ^ k * (bb k * ext0 r k) := by
  have := hQ k
  rw [sOf, mul_div_cancel₀]; linarith

lemma ext0_mem {r : Fin n → ℝ} (hr : r ∈ Set.Icc (0 : Fin n → ℝ) 1) (k : ℕ) :
    0 ≤ ext0 r k ∧ ext0 r k ≤ 1 := by
  unfold ext0
  split_ifs with h
  · exact ⟨hr.1 _, hr.2 _⟩
  · norm_num

lemma box_sOf (hQ : ∀ i, 4 ≤ Q i) {r : Fin n → ℝ} (hr : r ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    Box Q (sOf Q r) := by
  constructor
  · rw [mul_sOf hQ]
    obtain ⟨a, b⟩ := ext0_mem hr 0
    simp only [bb, if_true, pow_zero, one_mul]
    constructor <;> linarith
  · intro k hk
    rw [mul_sOf hQ]
    obtain ⟨a, b⟩ := ext0_mem hr k
    simp only [bb, show k ≠ 0 by omega, if_false]
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> constructor <;> linarith

lemma near_sOf (hQ : ∀ i, 4 ≤ Q i) (r r' : Fin n → ℝ) :
    Near Q (sOf Q r) (sOf Q r') (dist r r') := by
  have key : ∀ k, |Q k * sOf Q r k - Q k * sOf Q r' k| ≤ bb k * dist r r' := by
    intro k
    rw [mul_sOf hQ, mul_sOf hQ, show 1 + (-1) ^ k * (bb k * ext0 r k) -
      (1 + (-1) ^ k * (bb k * ext0 r' k)) = (-1) ^ k * (bb k * (ext0 r k - ext0 r' k)) by ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_pos (bb_pos k)]
    refine mul_le_mul_of_nonneg_left ?_ (bb_pos k).le
    unfold ext0
    split_ifs with h
    · exact dist_le_pi_dist r r' ⟨k, h⟩
    · simp
  refine ⟨by simpa [bb] using key 0, fun k hk => ?_⟩
  simpa [bb, show k ≠ 0 by omega] using key k

/-- The map of the contraction. -/
def Tm (n : ℕ) (Q : ℕ → ℝ) (r : Fin n → ℝ) : Fin n → ℝ := fun i => R n Q (sOf Q r) i / bb i

lemma Tm_maps (hQ : ∀ i, 4 ≤ Q i) :
    Set.MapsTo (Tm n Q) (Set.Icc (0 : Fin n → ℝ) 1) (Set.Icc (0 : Fin n → ℝ) 1) := by
  intro r hr
  have B := box_sOf hQ hr
  have key : ∀ i : Fin n, 0 ≤ Tm n Q r i ∧ Tm n Q r i ≤ 1 := by
    intro i
    have b : 0 ≤ R n Q (sOf Q r) i ∧ R n Q (sOf Q r) i ≤ bb i := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · rw [h]; simpa [bb] using B.R0 (n := n) hQ
      · simpa [bb, show (i : ℕ) ≠ 0 by omega] using B.R1 (n := n) hQ h
    exact ⟨div_nonneg b.1 (bb_pos _).le, (div_le_one (bb_pos _)).2 b.2⟩
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

lemma Tm_lip (hQ : ∀ i, 4 ≤ Q i) {r r' : Fin n → ℝ} (hr : r ∈ Set.Icc (0 : Fin n → ℝ) 1)
    (hr' : r' ∈ Set.Icc (0 : Fin n → ℝ) 1) : dist (Tm n Q r) (Tm n Q r') ≤ 0.9 * dist r r' := by
  have B := box_sOf hQ hr
  have B' := box_sOf hQ hr'
  have N := near_sOf hQ r r'
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Real.dist_eq, Tm, Tm, ← sub_div, abs_div, abs_of_pos (bb_pos _), div_le_iff₀ (bb_pos _),
    mul_comm _ (bb _)]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · rw [h]; simpa [bb] using R0_lip (n := n) hQ B B' N
  · simpa [bb, show (i : ℕ) ≠ 0 by omega] using R1_lip (n := n) hQ B B' N h

lemma exists_fix (n : ℕ) (hQ : ∀ i, 4 ≤ Q i) :
    ∃ r ∈ Set.Icc (0 : Fin n → ℝ) 1, Tm n Q r = r := by
  have hc : ContractingWith (9 / 10 : NNReal) ((Tm_maps (n := n) hQ).restrict _ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    refine (Tm_lip hQ a.2 b.2).trans_eq ?_
    push_cast; norm_num [Subtype.dist_eq]
  obtain ⟨r, hr, hf, -⟩ := hc.exists_fixedPoint' isClosed_Icc.isComplete (Tm_maps hQ)
    (x := 0) ⟨le_rfl, fun _ => zero_le_one⟩ (edist_ne_top _ _)
  exact ⟨r, hr, hf⟩

lemma fix_unique (hQ : ∀ i, 4 ≤ Q i) {r r' : Fin n → ℝ} (hr : r ∈ Set.Icc (0 : Fin n → ℝ) 1)
    (hr' : r' ∈ Set.Icc (0 : Fin n → ℝ) 1) (h : Tm n Q r = r) (h' : Tm n Q r' = r') : r = r' := by
  have := Tm_lip hQ hr hr'
  rw [h, h'] at this
  exact dist_le_zero.1 (by linarith)

/-! From the fixed point to a solution. -/

lemma polyId_of_roots (h1 : y n = 1)
    (hinc : ∀ i j, i < j → j < n → Q i * y i < Q j * y j) (hv : ∀ i < n, 0 < Q i * y i)
    (h : ∀ i < n, ∏ k ∈ range (n + 1), (Q i * y i - y k) + (-1) ^ n * ∏ k ∈ range n, y k = 0) :
    PolyId n Q y := by
  classical
  open Polynomial in
  have key : (X * ∏ i ∈ range n, (X - C (Q i * y i)) : ℝ[X]) =
      ∏ k ∈ range (n + 1), (X - C (y k)) + C ((-1) ^ n * ∏ i ∈ range n, y i) := by
    have inj : Set.InjOn (fun i => Q i * y i) (range n : Set ℕ) := by
      intro i hi j hj hij
      have hi := mem_range.1 hi
      have hj := mem_range.1 hj
      rcases lt_trichotomy i j with l | l | l
      · exact absurd hij (hinc i j l hj).ne
      · exact l
      · exact absurd hij (hinc j i l hi).ne'
    have hcard : #(insert 0 ((range n).image fun i => Q i * y i)) = n + 1 := by
      rw [card_insert_of_notMem, card_image_of_injOn inj, card_range]
      simp only [mem_image, mem_range, not_exists, not_and]
      exact fun i hi => (hv i hi).ne'
    have m1 : (X * ∏ i ∈ range n, (X - C (Q i * y i)) : ℝ[X]).Monic :=
      monic_X.mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _)
    have m2 : (∏ k ∈ range (n + 1), (X - C (y k)) : ℝ[X]).Monic :=
      monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have d1 : (X * ∏ i ∈ range n, (X - C (Q i * y i)) : ℝ[X]).degree = (n + 1 : ℕ) := by
      rw [degree_mul, degree_prod, sum_congr rfl fun i _ => degree_X_sub_C _]; simp [add_comm]
    have d2 : (∏ k ∈ range (n + 1), (X - C (y k)) : ℝ[X]).degree = (n + 1 : ℕ) := by
      rw [degree_prod]; simp
    refine eq_of_degree_sub_lt_of_eval_finset_eq
      (insert 0 ((range n).image fun i => Q i * y i)) ?_ ?_
    · rw [hcard, ← sub_sub]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [← d1]
        exact degree_sub_lt_left (by rw [d1, d2]) m1.ne_zero (by rw [m1.leadingCoeff, m2.leadingCoeff])
      · exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos n)
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · simp only [eval_mul, eval_X, zero_mul, eval_add, eval_C, eval_prod, eval_sub,
          prod_range_succ _ n, h1, zero_sub, prod_neg, card_range]
        ring
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        have hi' := mem_range.1 hi
        simp only [eval_mul, eval_X, eval_add, eval_C, eval_prod, eval_sub]
        rw [h i hi', prod_eq_zero hi (sub_self _), mul_zero]
  intro z
  have := congrArg (Polynomial.eval z) key
  simpa [Polynomial.eval_prod] using this

lemma sol_of_fix (hQ : ∀ i, 4 ≤ Q i) {r : Fin n → ℝ} (hr : r ∈ Set.Icc (0 : Fin n → ℝ) 1)
    (h : Tm n Q r = r) : Sol n Q fun k => ∏ j ∈ Ico k n, sOf Q r j := by
  have B := box_sOf hQ hr
  set s := sOf Q r with hs
  set y : ℕ → ℝ := fun k => ∏ j ∈ Ico k n, s j with hy
  have h1 : y n = 1 := by simp [hy]
  have hpos : ∀ k, 0 < y k := fun k => prod_pos fun j _ => (B.sk hQ j).1
  have hst : ∀ k < n, y k = s k * y (k + 1) := fun k hk => prod_eq_prod_Ico_succ_bot hk _
  have hlt : ∀ k < n, y k < y (k + 1) := fun k hk => by
    rw [hst k hk]; nlinarith [hpos (k + 1), (B.sk hQ k).2]
  have hmono : ∀ i j, i < j → j ≤ n → y i < y j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro hj; exact hlt i (by omega)
    | succ j hij ih => intro hj; exact (ih (by omega)).trans (hlt j (by omega))
  have hstep : ∀ k, k + 1 < n → Q k * y k < Q (k + 1) * y (k + 1) := by
    intro k hk
    have a := hst k (by omega)
    have b := hpos (k + 1)
    have c := hQ (k + 1)
    have : Q k * s k ≤ 1.8 := by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · exact B.zero.2
      · exact (B.succ k h0).2.trans (by norm_num)
    rw [a, ← mul_assoc]
    nlinarith
  have hinc : ∀ i j, i < j → j < n → Q i * y i < Q j * y j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact hstep i
    | succ j hij ih => intro hj; exact (ih (by omega)).trans (hstep j hj)
  have hP : PolyId n Q y := by
    refine polyId_of_roots h1 hinc
      (fun i _ => mul_pos (by linarith [hQ i]) (hpos i)) fun i hi => ?_
    refine (link hQ s h1 (fun k _ => hpos k) hst hi (fun k hk => ?_) ?_).2 ?_
    · have := hmono k i hk hi.le
      have := hpos i; have := hQ i
      intro h; nlinarith
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · linarith [(B.U0 hQ (n - (0 + 1))).2.2]
      · linarith [(B.U1 hQ (n - (i + 1)) h0).2.2]
    · have e := congrFun h ⟨i, hi⟩
      rw [Tm, div_eq_iff (bb_pos _).ne'] at e
      rw [e, hs, mul_sOf hQ, ext0, dif_pos hi]; ring
  exact ⟨h1, fun i _ => hpos i, fun i hi => hlt i (by omega), (powerSum_iff_polyId n Q y h1).2 hP⟩

/-! From a solution to the fixed point. -/

lemma Sol.ord (hQ : ∀ i, 4 ≤ Q i) (h : Sol n Q y) : Ord n Q y := by
  refine ⟨hQ, h.one, fun i hi => ?_, fun i hi => ?_, (powerSum_iff_polyId n Q y h.one).1 h.eq⟩
  · rcases hi.eq_or_lt with rfl | hi
    · rw [h.one]; norm_num
    · exact h.pos i hi
  · rcases (by omega : i + 1 < n ∨ i + 1 = n) with h1 | h1
    · exact h.lt i h1
    · rw [h1, h.one]
      have e := h.eq 1 le_rfl (by omega)
      simp only [pow_one] at e
      have := single_le_sum (f := fun j => (Q j - 1) * y j) (s := range n)
        (fun j hj => mul_nonneg (by linarith [hQ j]) (h.pos j (mem_range.1 hj)).le) (mem_range.2 hi)
      nlinarith [h.pos i hi, hQ i]

/-- The coordinates of an ordered solution. -/
lemma Sol.fix (hQ : ∀ i, 4 ≤ Q i) (h : Sol n Q y) : ∃ r ∈ Set.Icc (0 : Fin n → ℝ) 1,
    Tm n Q r = r ∧ ∀ k < n, y k = sOf Q r k * y (k + 1) := by
  have O := h.ord hQ
  set w : ℕ → ℝ := fun k => Q k * y k / y (k + 1) with hw
  have wb : ∀ k < n, 0 ≤ (-1) ^ k * (w k - 1) / bb k ∧ (-1) ^ k * (w k - 1) / bb k ≤ 1 := by
    intro k hk
    have p := O.pos (k + 1) (by omega)
    rw [div_le_one (bb_pos k)]
    rcases Nat.even_or_odd k with he | ho
    · have l : 1 < w k := (one_lt_div p).2 (O.low he (by omega))
      rw [he.neg_one_pow, one_mul]
      refine ⟨div_nonneg (by linarith) (bb_pos k).le, ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · have : w 0 ≤ 1.8 := (div_le_iff₀ p).2 (O.zero hk)
        simp only [bb, if_true]; linarith
      · have : w k ≤ 1.07 := (div_le_iff₀ p).2 ((O.ratio _ k rfl h0 hk).2 he)
        simp only [bb, show k ≠ 0 by omega, if_false]; linarith
    · have l : w k < 1 := (div_lt_one p).2 (O.odd ho hk)
      rw [ho.neg_one_pow]
      refine ⟨div_nonneg (by linarith) (bb_pos k).le, ?_⟩
      obtain ⟨m, rfl⟩ := ho
      have : 0.93 ≤ w (2 * m + 1) := (le_div_iff₀ p).2 (O.odd_low (e := 2 * m) (by simp) hk)
      simp only [bb, show 2 * m + 1 ≠ 0 by omega, if_false]; linarith
  set r : Fin n → ℝ := fun k => (-1) ^ (k : ℕ) * (w k - 1) / bb k with hr
  have rI : r ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨fun k => (wb k k.2).1, fun k => (wb k k.2).2⟩
  have sg : ∀ k : ℕ, ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := fun k => by rw [← mul_pow]; simp
  have hs : ∀ k < n, y k = sOf Q r k * y (k + 1) := by
    intro k hk
    have p := (O.pos (k + 1) (by omega)).ne'
    have q : Q k ≠ 0 := by linarith [hQ k]
    have b := (bb_pos k).ne'
    have : Q k * sOf Q r k = w k := by
      rw [mul_sOf hQ, ext0, dif_pos hk, hr]
      rw [mul_div_cancel₀ _ b, ← mul_assoc, sg]; ring
    apply mul_left_cancel₀ q
    rw [← mul_assoc, this, hw]; field_simp
  have B := box_sOf hQ rI
  refine ⟨r, rI, ?_, hs⟩
  funext i
  have hi := i.2
  have L := (link hQ (sOf Q r) O.one O.pos hs hi (fun k hk => ?_) ?_).1 ?_
  · rw [mul_sOf hQ, ext0, dif_pos hi] at L
    rw [Tm, div_eq_iff (bb_pos _).ne']
    have := congrArg (fun t => (-1 : ℝ) ^ (i : ℕ) * t) L
    linear_combination -this + (bb i * r i - R n Q (sOf Q r) i) * sg i
  · have := O.mono hk hi.le
    have := O.pos i hi.le; have := hQ i
    intro h; nlinarith
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [h0]; linarith [(B.U0 hQ (n - (0 + 1))).2.2]
    · linarith [(B.U1 hQ (n - (i + 1)) h0).2.2]
  · have := O.id (Q i * y i)
    rw [prod_eq_zero (f := fun j => Q i * y i - Q j * y j) (mem_range.2 hi) (sub_self _),
      mul_zero] at this
    exact this.symm

/-- **The system.** For real `Q i ≥ 4` the system `∑ (Q i ^ k - 1) y i ^ k = 1`, `k = 1, …, n`,
has exactly one solution with `0 < y 0 < y 1 < … < y (n-1)`. -/
theorem system_existsUnique (n : ℕ) (hQ : ∀ i, 4 ≤ Q i) :
    ∃ y, Sol n Q y ∧ ∀ y', Sol n Q y' → ∀ i < n, y' i = y i := by
  obtain ⟨r, hr, hf⟩ := exists_fix n hQ
  refine ⟨_, sol_of_fix hQ hr hf, fun y' h' => ?_⟩
  obtain ⟨r', hr', hf', hs⟩ := h'.fix hQ
  obtain rfl := fix_unique hQ hr hr' hf hf'
  have key : ∀ m k, k + m = n → y' k = ∏ j ∈ Ico k n, sOf Q r j := by
    intro m
    induction m with
    | zero => intro k hk; obtain rfl : k = n := by omega
              simp [h'.one]
    | succ m ih =>
      intro k hk
      rw [hs k (by omega), ih (k + 1) (by omega), prod_eq_prod_Ico_succ_bot (show k < n by omega)]
  exact fun i hi => key (n - i) i (by omega)

/-! ## 9. The inequality -/

/-- What the fixed point says about an ordered solution. -/
lemma Sol.data (hQ : ∀ i, 4 ≤ Q i) (h : Sol n Q y) : ∃ s, Box Q s ∧
    (∀ k < n, y k = s k * y (k + 1)) ∧ ∀ i < n, |Q i * s i - 1| = R n Q s i := by
  obtain ⟨r, hr, hf, hs⟩ := h.fix hQ
  have B := box_sOf hQ hr
  refine ⟨_, B, hs, fun i hi => ?_⟩
  have e := congrFun hf ⟨i, hi⟩
  rw [Tm, div_eq_iff (bb_pos _).ne'] at e
  rw [mul_sOf hQ, ext0, dif_pos hi, add_sub_cancel_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (mul_nonneg (bb_pos i).le (hr.1 _)), e, mul_comm]

/-- The coefficient of `z` in the identity (2). -/
lemma prodQ (hpos : ∀ k ≤ n, 0 < y k) (h1 : y n = 1) (h : PolyId n Q y) :
    ∏ i ∈ range n, Q i = ∑ k ∈ range (n + 1), (y k)⁻¹ := by
  have hP : 0 < ∏ i ∈ range n, y i := prod_pos fun i hi => hpos i (mem_range.1 hi).le
  have d1 : HasDerivAt (fun z : ℝ => z * ∏ i ∈ range n, (z - Q i * y i))
      (∏ i ∈ range n, (0 - Q i * y i)) 0 := by
    have c : DifferentiableAt ℝ (fun z : ℝ => ∏ i ∈ range n, (z - Q i * y i)) 0 := by fun_prop
    simpa using (hasDerivAt_id (0 : ℝ)).fun_mul c.hasDerivAt
  have d2 : HasDerivAt (fun z : ℝ => ∏ k ∈ range (n + 1), (z - y k) + (-1) ^ n * ∏ i ∈ range n, y i)
      (∑ k ∈ range (n + 1), (∏ j ∈ (range (n + 1)).erase k, (0 - y j)) • (1 : ℝ)) 0 :=
    (HasDerivAt.fun_finsetProd fun k _ => (hasDerivAt_id (0 : ℝ)).sub_const (y k)).add_const _
  have e := d1.unique ((funext h : (fun z : ℝ => z * ∏ i ∈ range n, (z - Q i * y i)) = _) ▸ d2)
  have e2 : ∀ k ∈ range (n + 1), (∏ j ∈ (range (n + 1)).erase k, (0 - y j)) • (1 : ℝ) =
      ((-1) ^ n * ∏ i ∈ range n, y i) * (y k)⁻¹ := by
    intro k hk
    have p := (hpos k (Nat.lt_succ_iff.1 (mem_range.1 hk))).ne'
    have : y k * ∏ j ∈ (range (n + 1)).erase k, y j = ∏ i ∈ range n, y i := by
      rw [mul_prod_erase _ _ hk, prod_range_succ, h1, mul_one]
    simp only [zero_sub, prod_neg, card_erase_of_mem hk, card_range, Nat.add_sub_cancel, smul_eq_mul,
      mul_one]
    rw [← this]; field_simp
  rw [sum_congr rfl e2, ← mul_sum] at e
  simp only [zero_sub, prod_neg, card_range, prod_mul_distrib] at e
  have m : (-1 : ℝ) ^ n * ∏ i ∈ range n, y i ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hP.ne'
  apply mul_left_cancel₀ m
  linear_combination e

lemma geo_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (m : ℕ) : ∑ k ∈ range m, x ^ k ≤ (1 - x)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun _ _ => pow_nonneg h0 _

lemma Box.prod_le (hQ : ∀ i, 4 ≤ Q i) (h : Box Q s) (i : ℕ) :
    0 < ∏ j ∈ range i, s j ∧ ∏ j ∈ range (i + 1), s j ≤ 0.45 * 0.2675 ^ i := by
  refine ⟨prod_pos fun j _ => (h.sk hQ j).1, ?_⟩
  rw [prod_range_succ', mul_comm]
  refine mul_le_mul (h.s0 hQ).2 ?_ (prod_nonneg fun j _ => (h.sk hQ _).1.le) (by norm_num)
  calc _ ≤ ∏ _j ∈ range i, (0.2675 : ℝ) :=
        prod_le_prod (fun j _ => (h.sk hQ _).1.le) fun j _ => (h.s1 hQ (by omega)).2
    _ = _ := by simp

lemma dn_le (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 0.45) : ∀ i q, 0 ≤ q → q ≤ 0.25 →
    dn s (i + 1) q ≤ 1.127 * (q * ∏ j ∈ range (i + 1), s j) := by
  intro i
  induction i with
  | zero =>
    intro q h0 h1
    obtain ⟨a, b⟩ := hs 0
    have c : 0 ≤ q * s 0 := mul_nonneg h0 a
    have : q * s 0 ≤ 0.1125 := by nlinarith
    simp only [dn, mul_one, zero_add, prod_range_one]
    rw [div_le_iff₀ (by linarith)]; nlinarith
  | succ i ih =>
    intro q h0 h1
    obtain ⟨a, b⟩ := hs (i + 1)
    have c : 0 ≤ q * s (i + 1) := mul_nonneg h0 a
    have c1 : q * s (i + 1) ≤ 0.1125 := by nlinarith
    obtain ⟨g0, g1⟩ := g_bounds c c1
    have L := ih (q * s (i + 1)) c (by linarith)
    have d0 := (dn_bounds hs (i + 1) (q * s (i + 1)) c (by linarith)).1
    rw [dn, prod_range_succ _ (i + 1)]
    calc _ ≤ 1 * dn s (i + 1) (q * s (i + 1)) := mul_le_mul_of_nonneg_right (by linarith) d0
      _ ≤ _ := by rw [one_mul]; refine L.trans_eq ?_; ring

/-- One term with index at least 1. -/
lemma term_le (hQ : ∀ i, 4 ≤ Q i) (h : Sol n Q y) (hB : Box Q s)
    (hs : ∀ k < n, y k = s k * y (k + 1)) (hR : ∀ i < n, |Q i * s i - 1| = R n Q s i) {i : ℕ}
    (hi : i + 1 < n) : √(y (i + 2)) * |√(Q (i + 1) * s (i + 1)) - 1| ≤
      (0.1094 * 0.5173 ^ i) * √(y 0) := by
  have O := h.ord hQ
  have hy0 : ∀ k ≤ n, y 0 = (∏ j ∈ range k, s j) * y k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro hk; rw [ih (by omega), prod_range_succ, mul_assoc, ← hs k (by omega)]
  obtain ⟨b1, b2⟩ := hB.succ (i + 1) (by omega)
  obtain ⟨p0, p1, q0, q1⟩ := invQ hQ (i + 1)
  have qq := hQ (i + 1)
  set w := Q (i + 1) * s (i + 1) with hw
  set π := ∏ j ∈ range (i + 1), s j with hπ
  have π0 : 0 < π := (hB.prod_le hQ (i + 1)).1
  have π1 : π ≤ 0.45 * 0.2675 ^ i := (hB.prod_le hQ i).2
  set ξ := (Q (i + 1))⁻¹ * π with hξ
  have ξ0 : 0 < ξ := mul_pos p0 π0
  have ξ1 : ξ ≤ 0.1125 * 0.2675 ^ i := by
    calc ξ ≤ 0.25 * (0.45 * 0.2675 ^ i) := mul_le_mul p1 π1 π0.le (by norm_num)
      _ = _ := by ring
  have r1 : |w - 1| ≤ 0.617 * ξ := by
    rw [hw, hR (i + 1) hi, R]
    obtain ⟨-, -, u⟩ := hB.U1 hQ (n - (i + 1 + 1)) (i := i + 1) (by omega)
    have hs' := fun k => (⟨(hB.sk hQ k).1.le, (hB.sk hQ k).2⟩ : 0 ≤ s k ∧ s k ≤ 0.45)
    have L := dn_le hs' i (Q (i + 1))⁻¹ p0.le p1
    have d0 := (dn_bounds hs' (i + 1) (Q (i + 1))⁻¹ p0.le p1).1
    rw [div_le_iff₀ (by linarith)]
    have m1 := mul_le_mul q1 L d0 (by norm_num)
    have m2 := mul_le_mul_of_nonneg_left u (show 0 ≤ 0.617 * ξ by positivity)
    have : 1 / 3 * (1.127 * ξ) ≤ 0.617 * ξ * 0.609 := by nlinarith
    exact m1.trans (this.trans m2)
  have py := O.pos (i + 2) (by omega)
  have py0 := O.pos 0 (by omega)
  have e0 : y 0 = ξ * w * y (i + 2) := by
    rw [hy0 (i + 1) (by omega), ← hπ, hs (i + 1) hi, hξ, hw]
    have : Q (i + 1) ≠ 0 := by linarith
    field_simp
  -- compare squares
  have sw : 0.964 ≤ √w := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have sq : √w * √w = w := Real.mul_self_sqrt (by linarith)
  have t1 : |√w - 1| * 1.964 ≤ |w - 1| := by
    have : w - 1 = (√w - 1) * (√w + 1) := by linear_combination -sq
    rw [this, abs_mul, abs_of_pos (show 0 < √w + 1 by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have t2 : |√w - 1| ≤ 0.3142 * ξ := by nlinarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt py.le, Real.sq_sqrt py0.le, e0]
  have t3 : |√w - 1| ^ 2 ≤ (0.3142 * ξ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) t2 2
  have t4 : (0.2675 : ℝ) ^ i ≤ (0.5173 ^ i) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have t5 : (0.3142 * ξ) ^ 2 ≤ (0.1094 * 0.5173 ^ i) ^ 2 * (ξ * w) := by
    have : (0.3142 * ξ) ^ 2 = ξ * (0.3142 ^ 2 * ξ) := by ring
    rw [this, show (0.1094 * 0.5173 ^ i) ^ 2 * (ξ * w) =
      ξ * (0.1094 ^ 2 * (0.5173 ^ i) ^ 2 * w) by ring]
    refine mul_le_mul_of_nonneg_left ?_ ξ0.le
    have z : (0 : ℝ) ≤ (0.5173 ^ i) ^ 2 := by positivity
    have z2 : (0.5173 ^ i) ^ 2 * 0.93 ≤ (0.5173 ^ i) ^ 2 * w := mul_le_mul_of_nonneg_left b1 z
    nlinarith
  calc y (i + 2) * |√w - 1| ^ 2 ≤ y (i + 2) * ((0.1094 * 0.5173 ^ i) ^ 2 * (ξ * w)) :=
        mul_le_mul_of_nonneg_left (t3.trans t5) py.le
    _ = _ := by ring

/-- **The inequality**, for real numbers `q i ≥ 2`. The distance of the weights `√(y i)` from the place values. -/
theorem sum_dist_le {q : ℕ → ℝ} (hq : ∀ i, 2 ≤ q i) (h : Sol n (fun i => q i ^ 2) y) :
    ∑ i ∈ range n, (q i - 1) * |√(y i) - ∏ j ∈ Ico i n, (q j)⁻¹| ≤
      0.8 * ∏ i ∈ range n, (q i)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hQ : ∀ i, 4 ≤ (fun i => q i ^ 2) i := fun i => by have := hq i; simp only; nlinarith
  have O := h.ord hQ
  obtain ⟨s, B, hs, hR⟩ := h.data hQ
  set a : ℕ → ℝ := fun k => √(y k) with ha
  set e : ℕ → ℝ := fun k => ∏ j ∈ Ico k (m + 1), (q j)⁻¹ with he
  set d : ℕ → ℝ := fun k => |a k - e k| with hd
  set δ : ℕ → ℝ := fun k => a (k + 1) * |√(q k ^ 2 * s k) - 1| with hδ
  have an : ∀ k, 0 ≤ a k := fun k => Real.sqrt_nonneg _
  have q0 : ∀ k, 0 < q k := fun k => by linarith [hq k]
  have qa : ∀ k < m + 1, q k * a k = √(q k ^ 2 * s k) * a (k + 1) := by
    intro k hk
    have p := (O.pos (k + 1) (by omega)).le
    have sp := (B.sk hQ k).1
    rw [ha]; simp only
    rw [hs k hk, Real.sqrt_mul (by positivity) (s k), Real.sqrt_mul sp.le, Real.sqrt_sq (q0 k).le]
    ring
  have step : ∀ k < m + 1, q k * d k ≤ δ k + d (k + 1) := by
    intro k hk
    have ee : q k * e k = e (k + 1) := by
      simp only [he]
      rw [prod_eq_prod_Ico_succ_bot hk, ← mul_assoc, mul_inv_cancel₀ (q0 k).ne', one_mul]
    have : q k * (a k - e k) = a (k + 1) * (√(q k ^ 2 * s k) - 1) + (a (k + 1) - e (k + 1)) := by
      rw [mul_sub, ee, qa k hk]; ring
    calc q k * d k = |q k * (a k - e k)| := by rw [abs_mul, abs_of_pos (q0 k)]
      _ ≤ _ := by
        rw [this]; refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (an _)]
  have dn0 : d (m + 1) = 0 := by simp [hd, ha, he, h.one]
  have tel : ∀ l ≤ m, ∑ k ∈ range l, (q (k + 1) - 1) * d (k + 1) + d 1 ≤
      ∑ k ∈ range l, δ (k + 1) + d (l + 1) := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      have := ih (by omega)
      have := step (l + 1) (by omega)
      rw [sum_range_succ, sum_range_succ]; linarith
  have T := tel m le_rfl
  rw [dn0, add_zero] at T
  -- the terms with index at least 1
  have T1 : ∑ k ∈ range m, δ (k + 1) ≤ 0.2267 * a 0 := by
    calc _ ≤ ∑ k ∈ range m, (0.1094 * 0.5173 ^ k) * a 0 := sum_le_sum fun k hk =>
          term_le hQ h B hs hR (by have := mem_range.1 hk; omega)
      _ = (0.1094 * ∑ k ∈ range m, 0.5173 ^ k) * a 0 := by rw [mul_sum, sum_mul]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (an 0)
        have := geo_le (x := 0.5173) (by norm_num) (by norm_num) m
        norm_num at this ⊢; linarith
  -- the term with index 0
  have T0 : (q 0 - 1) * d 0 ≤ 0.3901 * a 0 + d 1 := by
    have h2 := hq 0
    set t := √(q 0 ^ 2 * s 0) with ht
    have w1 := B.zero
    have tt : t * t = q 0 ^ 2 * s 0 := Real.mul_self_sqrt (by linarith)
    have t1 : 1 ≤ t := Real.le_sqrt_of_sq_le (by linarith)
    have hr : q 0 ^ 2 * s 0 - 1 ≤ (q 0 ^ 2 - 1)⁻¹ / 0.4273 := by
      have := hR 0 (by omega)
      rw [abs_of_nonneg (by linarith)] at this
      rw [this, R]
      simp only [dn, mul_one]
      exact div_le_div_of_nonneg_left (inv_pos.2 (by nlinarith)).le (by norm_num)
        (B.U0 hQ (m + 1 - (0 + 1))).2.2
    have t2 : (q 0 - 1) * (t - 1) ≤ 0.3901 := by
      have i1 : t - 1 ≤ (q 0 ^ 2 * s 0 - 1) / 2 := by nlinarith
      have i2 : (q 0 - 1) * ((q 0 ^ 2 - 1)⁻¹ / 0.4273 / 2) = (q 0 + 1)⁻¹ / 0.8546 := by
        have : q 0 ^ 2 - 1 = (q 0 - 1) * (q 0 + 1) := by ring
        have n1 : q 0 - 1 ≠ 0 := by linarith
        have n2 : q 0 + 1 ≠ 0 := by linarith
        rw [this]; field_simp; norm_num
      have i3 : (q 0 + 1)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      calc _ ≤ (q 0 - 1) * ((q 0 ^ 2 - 1)⁻¹ / 0.4273 / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = _ := i2
        _ ≤ _ := by rw [div_le_iff₀ (by norm_num)]; refine i3.trans ?_; norm_num
    have S := step 0 (by omega)
    have Qa := qa 0 (by omega)
    have dl : δ 0 = a 1 * (t - 1) := by
      simp only [hδ, zero_add]; rw [← ht, abs_of_nonneg (by linarith)]
    rw [dl] at S
    simp only [zero_add] at S Qa
    rw [← ht] at Qa
    have d1n : 0 ≤ d 1 := abs_nonneg _
    have a1n := an 1
    -- multiply by q 0
    have M1 : (q 0 - 1) * (q 0 * d 0) ≤ (q 0 - 1) * (a 1 * (t - 1) + d 1) :=
      mul_le_mul_of_nonneg_left S (by linarith)
    have M2 : a 1 * ((q 0 - 1) * (t - 1)) ≤ a 1 * (0.3901 * t) :=
      mul_le_mul_of_nonneg_left (t2.trans (by linarith)) a1n
    have M3 : q 0 * ((q 0 - 1) * d 0) ≤ q 0 * (0.3901 * a 0 + d 1) := by
      have : q 0 * (0.3901 * a 0 + d 1) = 0.3901 * (t * a 1) + q 0 * d 1 := by rw [← Qa]; ring
      rw [this]; nlinarith
    exact le_of_mul_le_mul_left M3 (q0 0)
  -- the product of the q i
  have P : a 0 * ∏ i ∈ range (m + 1), q i ≤ 1.2707 := by
    have PQ := prodQ O.pos O.one O.id
    have hy0 : ∀ k < m + 1, y 0 * (y (k + 1))⁻¹ ≤ 0.45 * 0.2675 ^ k := by
      intro k hk
      have : y 0 = (∏ j ∈ range (k + 1), s j) * y (k + 1) := by
        induction k with
        | zero => simpa using hs 0 hk
        | succ k ih => rw [ih (by omega), prod_range_succ _ (k + 1), mul_assoc, ← hs (k + 1) hk]
      rw [this, mul_inv_cancel_right₀ (O.pos (k + 1) (by omega)).ne']
      exact (B.prod_le hQ k).2
    have S1 : y 0 * ∑ k ∈ range (m + 1 + 1), (y k)⁻¹ ≤ 1.6145 := by
      rw [sum_range_succ', mul_add, mul_inv_cancel₀ (O.pos 0 (by omega)).ne', mul_sum]
      have g1 := sum_le_sum fun k hk => hy0 k (mem_range.1 hk)
      rw [← mul_sum _ _ (0.45 : ℝ)] at g1
      have g2 := geo_le (x := 0.2675) (by norm_num) (by norm_num) (m + 1)
      norm_num at g1 g2 ⊢; linarith
    rw [← PQ] at S1
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [mul_pow, ← prod_pow]
    simp only [ha]
    rw [Real.sq_sqrt (O.pos 0 (by omega)).le]
    exact S1.trans (by norm_num)
  have Pp : 0 < ∏ i ∈ range (m + 1), q i := prod_pos fun i _ => q0 i
  rw [prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ Pp, sum_range_succ']
  have fin : ∑ k ∈ range m, (q (k + 1) - 1) * d (k + 1) + (q 0 - 1) * d 0 ≤ 0.6168 * a 0 := by
    linarith
  have := mul_le_mul_of_nonneg_right fin Pp.le
  exact this.trans (by nlinarith)

/-! ## 10. From moments to the system -/

section Moments
open PowerSeries

lemma theta_rescale (a : ℝ) (f : ℝ⟦X⟧) : theta (rescale a f) = rescale a (theta f) := by
  ext k; rw [coeff_theta, coeff_rescale, coeff_rescale, coeff_theta]; ring

/-- The series `sinh(X) / X`. Its coefficients are the moments of the uniform law, divided by `k!`. -/
def sig : ℝ⟦X⟧ := PowerSeries.mk fun k => if Even k then ((k + 1).factorial : ℝ)⁻¹ else 0

lemma sig_const : constantCoeff sig = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, sig, coeff_mk]; simp

lemma sig_ode : theta (theta sig) + theta sig = X ^ 2 * sig := by
  ext k
  rw [map_add, coeff_theta, coeff_theta, coeff_X_pow_mul']
  rcases k with _ | _ | k
  · simp
  · simp [sig]
  · simp only [sig, coeff_mk, show 2 ≤ k + 1 + 1 by omega, if_true, show k + 1 + 1 - 2 = k by omega,
      show Even (k + 1 + 1) ↔ Even k by simp [Nat.even_add_one]]
    split_ifs
    · rw [Nat.factorial_succ (k + 1 + 1), Nat.factorial_succ (k + 1)]
      have := (Nat.cast_ne_zero (R := ℝ)).2 (Nat.factorial_ne_zero (k + 1))
      push_cast; field_simp
    · simp

/-- The logarithmic derivative of `sinh(X) / X`, that is `X coth(X) - 1`. -/
def lam : ℝ⟦X⟧ := sig⁻¹ * theta sig

lemma sig_ne : (sig : ℝ⟦X⟧) ≠ 0 := fun h => by have := sig_const; rw [h] at this; simp at this

lemma theta_sig : theta sig = sig * lam := by
  rw [lam, ← mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [sig_const]; norm_num), one_mul]

lemma lam_riccati : theta lam + lam + lam * lam = X ^ 2 := by
  have h := sig_ode
  rw [theta_sig, theta_mul, theta_sig] at h
  apply mul_left_cancel₀ sig_ne
  linear_combination h

lemma lam_zero : coeff 0 lam = 0 := by
  have := congrArg (coeff 0) theta_sig
  rw [coeff_theta, Nat.cast_zero, zero_mul, coeff_zero_eq_constantCoeff_apply, map_mul, sig_const,
    one_mul] at this
  rw [coeff_zero_eq_constantCoeff_apply]; exact this.symm

lemma lam_odd {m : ℕ} (hm : Odd m) : coeff m lam = 0 := by
  have h1 : rescale (-1 : ℝ) sig = sig := by
    ext k; rw [coeff_rescale, sig, coeff_mk]
    split_ifs with h
    · rw [h.neg_one_pow, one_mul]
    · simp
  have h2 := congrArg (rescale (-1 : ℝ)) theta_sig
  rw [← theta_rescale, map_mul, h1, theta_sig] at h2
  have h3 := congrArg (coeff m) (mul_left_cancel₀ sig_ne h2)
  rw [coeff_rescale, hm.neg_one_pow] at h3
  linarith

lemma lam_rec (m : ℕ) : ((m : ℝ) + 1) * coeff m lam =
    (if m = 2 then 1 else 0) - ∑ x ∈ antidiagonal m, coeff x.1 lam * coeff x.2 lam := by
  have := congrArg (coeff m) lam_riccati
  rw [map_add, map_add, coeff_theta, coeff_mul, coeff_X_pow] at this
  linarith

/-- The coefficients of `X coth(X) - 1` of the orders 2, 4, 6, … alternate in sign. -/
lemma lam_sign : ∀ k, 1 ≤ k → 0 < (-1) ^ (k + 1) * coeff (2 * k) lam := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have rc := lam_rec (2 * k)
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
    · have a : antidiagonal (2 * 1) = {(0, 2), (1, 1), (2, 0)} := by decide
      rw [a] at rc
      have o : coeff 1 lam = 0 := lam_odd (by decide)
      simp [lam_zero, o] at rc
      norm_num; linarith
    · rw [if_neg (by omega), zero_sub] at rc
      have pos : 0 < ∑ x ∈ antidiagonal (2 * k), (-1) ^ k * (coeff x.1 lam * coeff x.2 lam) := by
        have nn : ∀ x ∈ antidiagonal (2 * k), 1 ≤ x.1 → 1 ≤ x.2 → Even x.1 →
            0 < (-1) ^ k * (coeff x.1 lam * coeff x.2 lam) := by
          rintro ⟨i, j⟩ hx hi hj ⟨u, rfl⟩
          have hx := mem_antidiagonal.1 hx
          simp only at hx hi hj ⊢
          obtain ⟨v, rfl⟩ : ∃ v, j = 2 * v := ⟨k - u, by omega⟩
          have e1 := ih u (by omega) (by omega)
          have e2 := ih v (by omega) (by omega)
          have e3 := mul_pos e1 e2
          rw [← two_mul]
          have : k = u + v := by omega
          rw [this]; refine e3.trans_eq ?_
          rw [pow_add, pow_succ, pow_succ]; ring
        refine sum_pos' (fun x hx => ?_) ⟨(2, 2 * k - 2), mem_antidiagonal.2 (by omega),
          nn _ (mem_antidiagonal.2 (by omega)) (by simp) (by simp only; omega) even_two⟩
        rcases Nat.even_or_odd x.1 with he | ho
        · rcases Nat.eq_zero_or_pos x.1 with h0 | h0
          · rw [h0, lam_zero]; simp
          · rcases Nat.eq_zero_or_pos x.2 with h1 | h1
            · rw [h1, lam_zero]; simp
            · exact (nn x hx h0 h1 he).le
        · rw [lam_odd ho]; simp
      rw [← mul_sum] at pos
      have : (0 : ℝ) < ((2 * k : ℕ) : ℝ) + 1 := by positivity
      refine (mul_pos_iff_of_pos_left this).1 ?_
      rw [mul_left_comm, rc, pow_succ]
      linarith

lemma lam_ne {k : ℕ} (hk : 1 ≤ k) : coeff (2 * k) lam ≠ 0 := fun h => by
  have := lam_sign k hk; rw [h] at this; simp at this

/-! The generating series of the moments. -/

/-- `exp (c X)`. -/
def ex (c : ℝ) : ℝ⟦X⟧ := rescale c (exp ℝ)

lemma ex_mul (a b : ℝ) : ex a * ex b = ex (a + b) := exp_mul_exp_eq_exp_add a b

lemma ex_zero : ex 0 = 1 := by ext k; simp [ex, coeff_one]

lemma ex_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ← ih, ex_mul]

lemma coeff_ex (c : ℝ) (k : ℕ) : coeff k (ex c) = c ^ k * (k.factorial : ℝ)⁻¹ := by
  simp [ex, coeff_rescale, coeff_exp]

lemma sig_ex (a : ℝ) : 2 * (PowerSeries.C a * X * rescale a sig) = ex a - ex (-a) := by
  ext k
  rw [← map_ofNat PowerSeries.C 2, coeff_C_mul, mul_assoc, coeff_C_mul, map_sub, coeff_ex, coeff_ex]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_rescale, sig, coeff_mk]
    rcases Nat.even_or_odd k with h | h
    · rw [if_pos h, h.add_one.neg_pow]; ring
    · rw [if_neg (Nat.not_even_iff_odd.2 h), h.add_one.neg_pow]; ring

/-- The values `p - 1, p - 3, …, 1 - p` of a digit with `p` values. -/
def digit (p : ℕ) (d : Fin p) : ℝ := (p : ℝ) - 1 - 2 * (d : ℕ)

/-- The mean of `(a_1 X_1 + … + a_n X_n)^k`, where `(X_1, …, X_n)` runs through all digits. -/
def digitMoment {n : ℕ} (p : Fin n → ℕ) (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ d : (j : Fin n) → Fin (p j), (∑ j, a j * digit (p j) (d j)) ^ k) / ∏ j, (p j : ℝ)

/-- The `k`-th moment of the uniform law on `[-1, 1]`. -/
def uniformMoment (k : ℕ) : ℝ := ∫ x in (-1 : ℝ)..1, x ^ k * (1 / 2)

lemma uniformMoment_eq (k : ℕ) : uniformMoment k = if Even k then 1 / ((k : ℝ) + 1) else 0 := by
  rw [uniformMoment, intervalIntegral.integral_mul_const, integral_pow]
  split_ifs with h
  · rw [h.add_one.neg_one_pow]; field_simp; norm_num
  · rw [(Nat.not_even_iff_odd.1 h).add_one.neg_one_pow]; simp

lemma one_digit {p : ℕ} (hp : 0 < p) {a : ℝ} (ha : a ≠ 0) :
    PowerSeries.C (p : ℝ)⁻¹ * (∑ d : Fin p, ex (a * digit p d)) * rescale a sig =
      rescale ((p : ℝ) * a) sig := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have tel : (∑ d : Fin p, ex (a * digit p d)) * (ex a - ex (-a)) = ex (p * a) - ex (-(p * a)) := by
    rw [sum_mul]
    have : ∀ d : Fin p, ex (a * digit p d) * (ex a - ex (-a)) =
        (fun k : ℕ => ex (a * (p - 2 * k)) - ex (a * (p - 2 * (k + 1 : ℕ)))) d := by
      intro d
      rw [mul_sub, ex_mul, ex_mul, digit]; simp only
      congr 2 <;> push_cast <;> ring
    rw [sum_congr rfl fun d _ => this d,
      Fin.sum_univ_eq_sum_range (fun k : ℕ => ex (a * (p - 2 * k)) - ex (a * (p - 2 * (k + 1 : ℕ)))) p,
      sum_range_sub']
    congr 2 <;> push_cast <;> ring
  have c0 : (2 : ℝ⟦X⟧) * (PowerSeries.C (p * a) * X) ≠ 0 := by
    have C0 : ∀ c : ℝ, c ≠ 0 → (PowerSeries.C c : ℝ⟦X⟧) ≠ 0 := fun c hc => by
      rwa [Ne, map_eq_zero_iff _ PowerSeries.C_injective]
    exact mul_ne_zero (by rw [← map_ofNat (PowerSeries.C (R := ℝ)) 2]; exact C0 2 two_ne_zero)
      (mul_ne_zero (C0 _ (mul_ne_zero hp' ha)) X_ne_zero)
  apply mul_left_cancel₀ c0
  have this : (PowerSeries.C (p : ℝ) : ℝ⟦X⟧) * PowerSeries.C (p : ℝ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hp', map_one]
  have h1 := sig_ex a
  have h2 := sig_ex (p * a)
  rw [map_mul] at h2 ⊢
  linear_combination (∑ d : Fin p, ex (a * digit p d)) * h1 + tel - h2 +
    (2 * PowerSeries.C a * X * (∑ d : Fin p, ex (a * digit p d)) * rescale a sig) * this

lemma gen_moment {n : ℕ} (p : Fin n → ℕ) (a : Fin n → ℝ) :
    (PowerSeries.mk fun k => digitMoment p a k * (k.factorial : ℝ)⁻¹) =
      ∏ j, (PowerSeries.C (p j : ℝ)⁻¹ * ∑ d : Fin (p j), ex (a j * digit (p j) d)) := by
  rw [prod_mul_distrib, ← map_prod, prod_univ_sum]
  ext k
  rw [coeff_mk, coeff_C_mul, map_sum, digitMoment, Fintype.piFinset_univ, prod_inv_distrib,
    div_mul_eq_mul_div, div_eq_inv_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [← ex_sum, coeff_ex]

/-- **Moments and the system.** The first `2n` moments agree if and only if the weights solve the system (1). -/
theorem moments_iff_system {n : ℕ} {p : Fin n → ℕ} (hp : ∀ j, 0 < p j) {a : Fin n → ℝ}
    (ha : ∀ j, a j ≠ 0) :
    (∀ k, 1 ≤ k → k ≤ 2 * n → digitMoment p a k = uniformMoment k) ↔
      ∀ k, 1 ≤ k → k ≤ n → ∑ j, (((p j : ℝ) ^ 2) ^ k - 1) * (a j ^ 2) ^ k = 1 := by
  set E : ℝ⟦X⟧ := PowerSeries.mk fun k => digitMoment p a k * (k.factorial : ℝ)⁻¹ with hE
  have h0 : digitMoment p a 0 = 1 := by
    have : ∏ j, (p j : ℝ) ≠ 0 := prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (hp j).ne'
    simp [digitMoment, this]
  have sc : ∀ c : ℝ, constantCoeff (rescale c sig) = 1 := fun c => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
      sig_const]; simp
  have s1 : (∀ k, 1 ≤ k → k ≤ 2 * n → digitMoment p a k = uniformMoment k) ↔
      X ^ (2 * n + 1) ∣ E - sig := by
    rw [X_pow_dvd_iff]
    have key : ∀ k, coeff k (E - sig) = (digitMoment p a k - uniformMoment k) *
        (k.factorial : ℝ)⁻¹ := by
      intro k
      rw [map_sub, hE, coeff_mk, sig, coeff_mk, uniformMoment_eq, sub_mul]
      congr 1
      split_ifs
      · rw [Nat.factorial_succ]; push_cast; rw [mul_inv, one_div]
      · simp
    have f0 : ∀ k : ℕ, (k.factorial : ℝ)⁻¹ ≠ 0 := fun k =>
      inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))
    constructor
    · intro h k hk
      rw [key]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [h0, uniformMoment_eq]; simp
      · rw [h k hk0 (by omega)]; simp
    · intro h k _ hk
      have := h k (by omega)
      rw [key] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (f0 k))
  have unit : IsUnit (∏ j, rescale (a j) sig) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_prod]; simp [sc]
  have s2 : (E - sig) * ∏ j, rescale (a j) sig =
      ∏ j, rescale ((p j : ℝ) * a j) sig - sig * ∏ j, rescale (a j) sig := by
    rw [sub_mul, hE, gen_moment, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun j _ => one_digit (hp j) (ha j)
  have L1 : ∀ c : Fin n → ℝ, theta (∏ j, rescale (c j) sig) =
      (∏ j, rescale (c j) sig) * ∑ j, rescale (c j) lam := fun c =>
    theta_prod _ _ _ fun j _ => by rw [theta_rescale, theta_sig, map_mul]
  have s3 := logDeriv_dvd_iff (f := ∏ j, rescale ((p j : ℝ) * a j) sig)
    (g := sig * ∏ j, rescale (a j) sig) (by rw [map_prod]; simp [sc])
    (by rw [map_mul, map_prod]; simp [sc, sig_const]) (L1 _)
    (G := lam + ∑ j, rescale (a j) lam)
    (by rw [theta_mul, L1, theta_sig]; ring) (2 * n + 1)
  rw [s1, ← unit.dvd_mul_right, s2, s3, X_pow_dvd_iff]
  have key : ∀ m, coeff m (∑ j, rescale ((p j : ℝ) * a j) lam - (lam + ∑ j, rescale (a j) lam)) =
      (∑ j, ((p j : ℝ) ^ m - 1) * a j ^ m - 1) * coeff m lam := by
    intro m
    simp only [map_sub, map_add, map_sum, coeff_rescale, sub_mul, sum_sub_distrib, one_mul, mul_pow,
      ← sum_mul]
    ring
  simp only [key]
  constructor
  · intro h k hk hkn
    have := (mul_eq_zero.1 (h (2 * k) (by omega))).resolve_right (lam_ne hk)
    simp only [← pow_mul]
    linarith
  · intro h m hm
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ho
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [add_zero, lam_zero, mul_zero]
      · have := h k hk (by omega)
        simp only [← pow_mul, two_mul] at this
        rw [this]; ring
    · rw [lam_odd ho, mul_zero]
end Moments

/-! ## 11. The conjecture -/

section Final
variable {p : Fin n → ℕ} {a : Fin n → ℝ}

/-- The weights `a_1 > a_2 > … > a_n > 0` are such that `a_1 X_1 + … + a_n X_n` has the same first
`2n` moments as the uniform law on `[-1, 1]`, where `X_j` is uniform on `p_j - 1, p_j - 3, …, 1 - p_j`
and the `X_j` are independent. -/
structure Matching (p : Fin n → ℕ) (a : Fin n → ℝ) : Prop where
  anti : StrictAnti a
  pos : ∀ j, 0 < a j
  moments : ∀ k, 1 ≤ k → k ≤ 2 * n → digitMoment p a k = uniformMoment k

/-- The numbers `p_j` in the order from the last to the first, continued by 2. -/
def qN (p : Fin n → ℕ) (i : ℕ) : ℝ := if h : i < n then (p (Fin.rev ⟨i, h⟩) : ℝ) else 2

/-- The squares of the weights in the order from the last to the first, continued by 1. -/
def yN (a : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then a (Fin.rev ⟨i, h⟩) ^ 2 else 1

lemma qN_rev (p : Fin n → ℕ) (j : Fin n) : qN p (Fin.rev j : Fin n) = p j := by
  rw [qN, dif_pos (Fin.rev j).2, Fin.eta, Fin.rev_rev]

lemma yN_rev (a : Fin n → ℝ) (j : Fin n) : yN a (Fin.rev j : Fin n) = a j ^ 2 := by
  rw [yN, dif_pos (Fin.rev j).2, Fin.eta, Fin.rev_rev]

lemma two_le_qN (hp : ∀ j, 2 ≤ p j) (i : ℕ) : 2 ≤ qN p i := by
  unfold qN; split_ifs
  · exact_mod_cast hp _
  · exact le_rfl

lemma sum_rev (F : ℕ → ℝ) : ∑ i ∈ range n, F i = ∑ j : Fin n, F (Fin.rev j : Fin n) := by
  rw [← Fin.sum_univ_eq_sum_range F n, ← Equiv.sum_comp Fin.revPerm (fun i : Fin n => F i)]
  rfl

lemma prod_rev (F : ℕ → ℝ) : ∏ i ∈ range n, F i = ∏ j : Fin n, F (Fin.rev j : Fin n) := by
  rw [← Fin.prod_univ_eq_prod_range F n, ← Equiv.prod_comp Fin.revPerm (fun i : Fin n => F i)]
  rfl

lemma place_rev (p : Fin n → ℕ) (j : Fin n) :
    ∏ k ∈ Ico (Fin.rev j : ℕ) n, (qN p k)⁻¹ = ∏ i ∈ Iic j, (p i : ℝ)⁻¹ := by
  symm
  refine prod_bij (fun i _ => (Fin.rev i : ℕ)) (fun i hi => ?_) (fun i _ i' _ h => ?_)
    (fun k hk => ?_) (fun i _ => by rw [qN_rev])
  · exact mem_Ico.2 ⟨Fin.le_def.1 (Fin.rev_le_rev.2 (mem_Iic.1 hi)), (Fin.rev i).2⟩
  · exact Fin.rev_injective (Fin.ext h)
  · have hk := mem_Ico.1 hk
    refine ⟨Fin.rev ⟨k, hk.2⟩, mem_Iic.2 ?_, by simp⟩
    rw [← Fin.rev_le_rev, Fin.rev_rev]; exact Fin.le_def.2 hk.1

lemma Matching.sol (hp : ∀ j, 2 ≤ p j) (h : Matching p a) :
    Sol n (fun i => qN p i ^ 2) (yN a) := by
  refine ⟨by simp [yN], fun i hi => ?_, fun i hi => ?_, fun k h1 h2 => ?_⟩
  · rw [yN, dif_pos hi]; exact pow_pos (h.pos _) 2
  · rw [yN, yN, dif_pos hi, dif_pos (show i < n by omega)]
    refine pow_lt_pow_left₀ (h.anti ?_) (h.pos _).le two_ne_zero
    rw [Fin.rev_lt_rev]; exact Fin.lt_def.2 (by simp)
  · rw [sum_rev]
    simp only [qN_rev, yN_rev]
    exact (moments_iff_system (fun j => by have := hp j; omega) fun j => (h.pos j).ne').1
      h.moments k h1 h2

lemma matching_of_sol (hp : ∀ j, 2 ≤ p j) {y : ℕ → ℝ} (h : Sol n (fun i => qN p i ^ 2) y) :
    Matching p fun j => √(y (Fin.rev j : Fin n)) := by
  have mono : ∀ i j, i < j → j < n → y i < y j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact h.lt i
    | succ j hij ih => intro hj; exact (ih (by omega)).trans (h.lt j hj)
  have pos : ∀ j : Fin n, 0 < √(y (Fin.rev j : Fin n)) := fun j =>
    Real.sqrt_pos.2 (h.pos _ (Fin.rev j).2)
  refine ⟨fun i j hij => ?_, pos, ?_⟩
  · exact Real.sqrt_lt_sqrt (h.pos _ (Fin.rev j).2).le
      (mono _ _ (Fin.lt_def.1 (Fin.rev_lt_rev.2 hij)) (Fin.rev i).2)
  · refine (moments_iff_system (fun j => by have := hp j; omega) fun j => (pos j).ne').2
      fun k h1 h2 => ?_
    have := h.eq k h1 h2
    rw [sum_rev] at this
    simp only [qN_rev] at this
    refine Eq.trans (sum_congr rfl fun j _ => ?_) this
    rw [Real.sq_sqrt (h.pos _ (Fin.rev j).2).le]

/-- The weights exist and are unique. -/
theorem existsUnique_matching (p : Fin n → ℕ) (hp : ∀ j, 2 ≤ p j) : ∃! a, Matching p a := by
  have hQ : ∀ i, 4 ≤ (fun i => qN p i ^ 2) i := fun i => by
    have := two_le_qN hp i; simp only; nlinarith
  obtain ⟨y, hy, hu⟩ := system_existsUnique n hQ
  refine ⟨_, matching_of_sol hp hy, fun b hb => ?_⟩
  funext j
  have := hu _ (hb.sol hp) (Fin.rev j) (Fin.rev j).2
  rw [yN_rev] at this
  rw [← this, Real.sqrt_sq (hb.pos j).le]

/-- The distance from the place values `1 / (p_1 ⋯ p_j)`, with the constant `4/5` in place of 1. -/
theorem Matching.sum_dist_le (hp : ∀ j, 2 ≤ p j) (h : Matching p a) :
    ∑ j, ((p j : ℝ) - 1) * |a j - ∏ i ∈ Iic j, (p i : ℝ)⁻¹| ≤ 4 / 5 * ∏ j, (p j : ℝ)⁻¹ := by
  have := SpecialMoments.sum_dist_le (two_le_qN hp) (h.sol hp)
  rw [sum_rev, prod_rev] at this
  simp only [qN_rev, yN_rev, place_rev] at this
  rw [show (4 / 5 : ℝ) = 0.8 by norm_num]
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) this
  rw [Real.sqrt_sq (h.pos j).le]

/-- **Conjecture 6 of G. Kuperberg, "Special moments".** Let `p_1, …, p_n ≥ 2` be integers, and let
`X_1, …, X_n` be independent, where `X_j` is uniform on `p_j - 1, p_j - 3, …, 1 - p_j`. There are
unique `a_1 > a_2 > … > a_n > 0` such that the first `2n` moments of `a_1 X_1 + … + a_n X_n` agree
with those of the uniform law on `[-1, 1]`. Moreover `∑ (p_j - 1) |a_j - 1 / (p_1 ⋯ p_j)|` is smaller
than `1 / (p_1 ⋯ p_n)`. -/
theorem conjecture_six (p : Fin n → ℕ) (hp : ∀ j, 2 ≤ p j) :
    (∃! a : Fin n → ℝ, StrictAnti a ∧ (∀ j, 0 < a j) ∧
      ∀ k, 1 ≤ k → k ≤ 2 * n → digitMoment p a k = uniformMoment k) ∧
    ∀ a : Fin n → ℝ, StrictAnti a → (∀ j, 0 < a j) →
      (∀ k, 1 ≤ k → k ≤ 2 * n → digitMoment p a k = uniformMoment k) →
      ∑ j, ((p j : ℝ) - 1) * |a j - ∏ i ∈ Iic j, (p i : ℝ)⁻¹| < ∏ j, (p j : ℝ)⁻¹ := by
  constructor
  · obtain ⟨a, ha, hu⟩ := existsUnique_matching p hp
    exact ⟨a, ⟨ha.anti, ha.pos, ha.moments⟩, fun b hb => hu b ⟨hb.1, hb.2.1, hb.2.2⟩⟩
  · intro a h1 h2 h3
    have P : 0 < ∏ j, (p j : ℝ)⁻¹ := prod_pos fun j _ => by
      have := hp j; exact inv_pos.2 (by exact_mod_cast (by omega : 0 < p j))
    have := Matching.sum_dist_le hp ⟨h1, h2, h3⟩
    linarith

/-- For every order `σ` of the indices there is exactly one solution with positive weights that
decrease in this order, `a (σ 1) > a (σ 2) > … > a (σ n) > 0`. -/
theorem existsUnique_order (p : Fin n → ℕ) (hp : ∀ j, 2 ≤ p j) (σ : Equiv.Perm (Fin n)) :
    ∃! a : Fin n → ℝ, StrictAnti (a ∘ σ) ∧ (∀ j, 0 < a j) ∧
      ∀ k, 1 ≤ k → k ≤ 2 * n → digitMoment p a k = uniformMoment k := by
  have key : ∀ a : Fin n → ℝ, (∀ j, 0 < a j) →
      ((∀ k, 1 ≤ k → k ≤ 2 * n → digitMoment (p ∘ σ) (a ∘ σ) k = uniformMoment k) ↔
        ∀ k, 1 ≤ k → k ≤ 2 * n → digitMoment p a k = uniformMoment k) := by
    intro a ha
    have h0 : ∀ j, 0 < p j := fun j => by have := hp j; omega
    rw [moments_iff_system h0 fun j => (ha j).ne',
      moments_iff_system (p := p ∘ σ) (a := a ∘ σ) (fun j => h0 (σ j)) fun j => (ha (σ j)).ne']
    refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ?_
    exact iff_of_eq (congrArg (· = 1)
      (Equiv.sum_comp σ fun j => (((p j : ℝ) ^ 2) ^ k - 1) * (a j ^ 2) ^ k))
  obtain ⟨b, hb, hu⟩ := existsUnique_matching (p ∘ σ) fun j => hp (σ j)
  have e : (b ∘ σ.symm) ∘ σ = b := by ext j; simp
  have pos : ∀ j, 0 < (b ∘ σ.symm) j := fun j => hb.pos _
  refine ⟨b ∘ σ.symm, ⟨by rw [e]; exact hb.anti, pos, (key _ pos).1 (by rw [e]; exact hb.moments)⟩,
    fun a ha => ?_⟩
  rw [← hu (a ∘ σ) ⟨ha.1, fun j => ha.2.1 _, (key a ha.2.1).2 ha.2.2⟩]
  ext j; simp

/-! ## 12. The ruler -/

/-- `p_1 p_2 ⋯ p_k`. -/
def PP (p : Fin n → ℕ) (k : ℕ) : ℝ := ∏ i ∈ univ.filter fun i : Fin n => i.val < k, (p i : ℝ)

lemma PP_pos (hp : ∀ j, 2 ≤ p j) (k : ℕ) : 0 < PP p k := prod_pos fun j _ => by
  have := hp j; exact_mod_cast (by omega : 0 < p j)

lemma PP_zero : PP p 0 = 1 := by simp [PP]

lemma PP_last : PP p n = ∏ j, (p j : ℝ) := by simp [PP]

lemma PP_succ (j : Fin n) : PP p (j + 1) = p j * PP p j := by
  have : (univ.filter fun i : Fin n => i.val < j + 1) =
      insert j (univ.filter fun i : Fin n => i.val < j) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [PP, this, prod_insert (by simp), PP]

lemma place_eq (j : Fin n) : ∏ i ∈ Iic j, (p i : ℝ)⁻¹ = (PP p (j + 1))⁻¹ := by
  rw [PP, ← prod_inv_distrib]
  refine prod_congr ?_ fun _ _ => rfl
  ext i; simp only [mem_Iic, mem_filter, mem_univ, true_and, Fin.le_def]; omega

/-- The number of a word of digits: its value in the number system with the mixed basis
`p_1, …, p_n`. The first digit counts most. -/
def word (p : Fin n → ℕ) (d : (j : Fin n) → Fin (p j)) : ℕ := ∑ j, (d j : ℕ) * ∏ i ∈ Ioi j, p i

lemma word_eq (hp : ∀ j, 2 ≤ p j) (d : (j : Fin n) → Fin (p j)) :
    (word p d : ℝ) / PP p n = ∑ j, ((d j : ℕ) : ℝ) * (PP p (j + 1))⁻¹ := by
  rw [word]; push_cast
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  have : PP p n = PP p (j + 1) * ∏ i ∈ Ioi j, (p i : ℝ) := by
    rw [PP_last, PP, ← prod_filter_mul_prod_filter_not univ fun i : Fin n => i.val < j + 1]
    congr 1
    refine prod_congr ?_ fun _ _ => rfl
    ext i; simp only [mem_Ioi, mem_filter, mem_univ, true_and, Fin.lt_def]; omega
  have h1 := (PP_pos hp (j + 1)).ne'
  have h2 : ∏ i ∈ Ioi j, (p i : ℝ) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by
    have := hp i; exact_mod_cast (by omega : p i ≠ 0)
  rw [this]; field_simp

/-- `(p_j - 1) / (p_1 ⋯ p_j)` is a difference. -/
lemma place_sub (hp : ∀ j, 2 ≤ p j) (j : Fin n) :
    ((p j : ℝ) - 1) * (PP p (j + 1))⁻¹ = (PP p j)⁻¹ - (PP p (j + 1))⁻¹ := by
  have h1 := (PP_pos hp j).ne'
  have h2 : (p j : ℝ) ≠ 0 := by have := hp j; exact_mod_cast (by omega : p j ≠ 0)
  rw [PP_succ]; field_simp

lemma tele (T : ℕ → ℝ) : ∑ j : Fin n, (T (j + 1) - T j) = T n - T 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => T (j + 1) - T j) n, sum_range_sub]

/-- With the place values as weights, the values are the centres of the parts. -/
lemma centre (hp : ∀ j, 2 ≤ p j) (d : (j : Fin n) → Fin (p j)) :
    ∑ j, (∏ i ∈ Iic j, (p i : ℝ)⁻¹) * digit (p j) (d j) =
      1 - (2 * (word p d : ℝ) + 1) / PP p n := by
  have h1 : ∑ j, ((p j : ℝ) - 1) * (PP p (j + 1))⁻¹ = 1 - (PP p n)⁻¹ := by
    have := tele (n := n) fun k => -(PP p k)⁻¹
    rw [PP_zero] at this
    rw [sum_congr rfl fun j _ => place_sub hp j]
    simp only [inv_one] at this
    rw [show 1 - (PP p n)⁻¹ = -(PP p n)⁻¹ - -1 by ring, ← this]
    exact sum_congr rfl fun j _ => by ring
  have h2 := word_eq hp d
  have : ∀ j, (∏ i ∈ Iic j, (p i : ℝ)⁻¹) * digit (p j) (d j) =
      ((p j : ℝ) - 1) * (PP p (j + 1))⁻¹ - 2 * (((d j : ℕ) : ℝ) * (PP p (j + 1))⁻¹) := fun j => by
    rw [place_eq, digit]; ring
  rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, ← mul_sum, h1, ← h2]
  ring

lemma word_lt_word (hp : ∀ j, 2 ≤ p j) {d d' : (j : Fin n) → Fin (p j)} {i : Fin n}
    (h1 : ∀ j < i, d j = d' j) (h2 : d i < d' i) : word p d < word p d' := by
  have P := PP_pos hp n
  set T : ℕ → ℝ := fun k => if k ≤ i then 0 else (PP p k)⁻¹ with hT
  have key : ∑ j : Fin n, (T (j + 1) - T j) ≤
      ∑ j, (((d' j : ℕ) : ℝ) - ((d j : ℕ) : ℝ)) * (PP p (j + 1))⁻¹ := by
    refine sum_le_sum fun j _ => ?_
    have q := inv_pos.2 (PP_pos hp ((j : ℕ) + 1))
    rcases lt_trichotomy j i with l | rfl | l
    · have l' := Fin.lt_def.1 l
      simp only [hT, show (j : ℕ) + 1 ≤ i by omega, show (j : ℕ) ≤ i by omega, if_true, h1 j l]
      simp
    · have : ((d j : ℕ) : ℝ) + 1 ≤ ((d' j : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 h2
      simp only [hT, show ¬ (j : ℕ) + 1 ≤ j by omega, le_refl, if_true, if_false, sub_zero]
      nlinarith
    · have l' := Fin.lt_def.1 l
      simp only [hT, show ¬ (j : ℕ) + 1 ≤ i by omega, show ¬ (j : ℕ) ≤ i by omega, if_false]
      have e := place_sub hp j
      have : ((d j : ℕ) : ℝ) ≤ (p j : ℝ) - 1 := by
        have : (d j : ℕ) + 1 ≤ p j := (d j).2
        have : ((d j : ℕ) : ℝ) + 1 ≤ p j := by exact_mod_cast this
        linarith
      have : (0 : ℝ) ≤ ((d' j : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
  rw [tele] at key
  simp only [hT, show ¬ n ≤ (i : ℕ) by omega, zero_le, if_true, if_false, sub_zero, sub_mul,
    sum_sub_distrib] at key
  rw [← word_eq hp, ← word_eq hp, ← sub_div] at key
  have := (inv_pos.2 P).trans_le key
  have := (div_pos_iff_of_pos_right P).1 this
  exact_mod_cast (sub_pos.1 this)

lemma word_injective (hp : ∀ j, 2 ≤ p j) : Function.Injective (word p) := by
  intro d d' h
  by_contra hne
  have ex : (univ.filter fun j => d j ≠ d' j).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne; exact ⟨j, by simpa using hj⟩
  set i := (univ.filter fun j => d j ≠ d' j).min' ex with hi
  have m1 : d i ≠ d' i := (mem_filter.1 (min'_mem _ ex)).2
  have m2 : ∀ j < i, d j = d' j := fun j hj => by
    by_contra hc
    exact absurd (min'_le _ j (mem_filter.2 ⟨mem_univ _, hc⟩)) (not_le.2 hj)
  rcases lt_or_gt_of_ne m1 with l | l
  · exact (word_lt_word hp m2 l).ne h
  · exact (word_lt_word hp (fun j hj => (m2 j hj).symm) l).ne' h

lemma word_lt (hp : ∀ j, 2 ≤ p j) (d : (j : Fin n) → Fin (p j)) : word p d < ∏ j, p j := by
  have P := PP_pos hp n
  have h1 : ∑ j, ((d j : ℕ) : ℝ) * (PP p (j + 1))⁻¹ ≤ ∑ j : Fin n, (-(PP p (j + 1))⁻¹ - -(PP p j)⁻¹) := by
    refine sum_le_sum fun j _ => ?_
    have q := inv_pos.2 (PP_pos hp ((j : ℕ) + 1))
    have : (d j : ℕ) + 1 ≤ p j := (d j).2
    have : ((d j : ℕ) : ℝ) + 1 ≤ p j := by exact_mod_cast this
    have e := place_sub hp j
    nlinarith
  rw [tele (fun k => -(PP p k)⁻¹), ← word_eq hp, PP_zero, div_le_iff₀ P] at h1
  have : (word p d : ℝ) < PP p n := by
    have : (-(PP p n)⁻¹ - -1⁻¹) * PP p n = PP p n - 1 := by field_simp; ring
    linarith
  rw [PP_last] at this
  exact_mod_cast this

/-- **The ruler.** Cut `[-1, 1]` into `p_1 ⋯ p_n` equal parts and number them from the right
end, beginning with 0. The value of the word `d` lies in the interior of the part `word p d`. -/
theorem Matching.mem_part (hp : ∀ j, 2 ≤ p j) (h : Matching p a) (d : (j : Fin n) → Fin (p j)) :
    ∑ j, a j * digit (p j) (d j) ∈ Set.Ioo (1 - 2 * ((word p d : ℝ) + 1) / ∏ j, (p j : ℝ))
      (1 - 2 * (word p d : ℝ) / ∏ j, (p j : ℝ)) := by
  have P := PP_pos hp n
  have D : |∑ j, a j * digit (p j) (d j) - ∑ j, (∏ i ∈ Iic j, (p i : ℝ)⁻¹) * digit (p j) (d j)| <
      ∏ j, (p j : ℝ)⁻¹ := by
    refine lt_of_le_of_lt ?_ ((conjecture_six p hp).2 a h.anti h.pos h.moments)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [← sub_mul, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have : (d j : ℕ) + 1 ≤ p j := (d j).2
    have : ((d j : ℕ) : ℝ) + 1 ≤ p j := by exact_mod_cast this
    have : (0 : ℝ) ≤ ((d j : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [digit, abs_le]; constructor <;> linarith
  rw [centre hp, prod_inv_distrib, ← PP_last] at D
  rw [← PP_last]
  have D := abs_lt.1 D
  have e1 : (2 * (word p d : ℝ) + 1) / PP p n = 2 * (word p d : ℝ) / PP p n + (PP p n)⁻¹ := by ring
  have e2 : 2 * ((word p d : ℝ) + 1) / PP p n = 2 * (word p d : ℝ) / PP p n + 2 * (PP p n)⁻¹ := by
    ring
  rw [e1] at D
  rw [e2]
  constructor <;> linarith [D.1, D.2]

/-- **The geometric interpretation.** Each of the `p_1 ⋯ p_n` equal open parts of `[-1, 1]` (part `m`
from the right end) contains the value of exactly one word of digits. -/
theorem Matching.ruler (hp : ∀ j, 2 ≤ p j) (h : Matching p a) {m : ℕ} (hm : m < ∏ j, p j) :
    ∃! d : (j : Fin n) → Fin (p j), ∑ j, a j * digit (p j) (d j) ∈
      Set.Ioo (1 - 2 * ((m : ℝ) + 1) / ∏ j, (p j : ℝ)) (1 - 2 * (m : ℝ) / ∏ j, (p j : ℝ)) := by
  have bij : Function.Bijective
      (fun d : (j : Fin n) → Fin (p j) => (⟨word p d, word_lt hp d⟩ : Fin (∏ j, p j))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun d d' e => word_injective hp (Fin.ext_iff.1 e), by simp⟩
  obtain ⟨d, hd⟩ := bij.2 ⟨m, hm⟩
  have hd : word p d = m := Fin.ext_iff.1 hd
  refine ⟨d, hd ▸ h.mem_part hp d, fun d' hd' => word_injective hp ?_⟩
  have h' := h.mem_part hp d'
  have P := PP_last (p := p) ▸ PP_pos hp n
  rw [hd]
  have l1 := hd'.1.trans h'.2
  have l2 := h'.1.trans hd'.2
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right P] at l1 l2
  have l1 : word p d' < m + 1 := by exact_mod_cast (by linarith : (word p d' : ℝ) < m + 1)
  have l2 : m < word p d' + 1 := by exact_mod_cast (by linarith : (m : ℝ) < word p d' + 1)
  omega

/-- The values come in the order of the dictionary: if two words differ first at the place `i`, and
the digit `d i` comes before `d' i` in the list `p_i - 1, p_i - 3, …, 1 - p_i`, then `d` has the larger
value. -/
theorem Matching.dictionary (hp : ∀ j, 2 ≤ p j) (h : Matching p a)
    {d d' : (j : Fin n) → Fin (p j)} {i : Fin n} (h1 : ∀ j < i, d j = d' j) (h2 : d i < d' i) :
    ∑ j, a j * digit (p j) (d' j) < ∑ j, a j * digit (p j) (d j) := by
  have P := PP_last (p := p) ▸ PP_pos hp n
  refine (h.mem_part hp d').2.trans_le (le_trans ?_ (h.mem_part hp d).1.le)
  have : (word p d : ℝ) + 1 ≤ word p d' := by exact_mod_cast word_lt_word hp h1 h2
  have := div_le_div_of_nonneg_right (show 2 * ((word p d : ℝ) + 1) ≤ 2 * word p d' by linarith) P.le
  linarith
end Final

end SpecialMoments

#print axioms SpecialMoments.conjecture_six
#print axioms SpecialMoments.existsUnique_order
#print axioms SpecialMoments.Matching.sum_dist_le
#print axioms SpecialMoments.Matching.mem_part
#print axioms SpecialMoments.Matching.ruler
#print axioms SpecialMoments.Matching.dictionary
#print axioms SpecialMoments.system_existsUnique
#print axioms SpecialMoments.sum_dist_le
#print axioms SpecialMoments.moments_iff_system
#print axioms SpecialMoments.uniformMoment_eq
