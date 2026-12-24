import Mathlib

/-!
# Herd immunity in households of equal size

F. Ball, L. Critcher, P. Neal and D. Sirl, *The impact of household structure on disease-induced herd
immunity*, J. Math. Biol. 87 (2023) 83, conjecture: if all households have the same size `n ≥ 2`,
the disease-induced herd immunity level (the approximation of the authors) is larger than the
vaccine-induced level. The names `(2.2)`, `(2.4)`, `(2.5)`, `(3.1)` below are formulas of that paper.

This file proves the statement about these formulas, for every `n ≥ 2` and every infectious period.

* `phi`: `φ_k = E e^(-λ_L k T)` for a random variable `T`.
* `beta`, `mu`: `β_k` and the mean outbreak size `μ_n`, as in (2.2). `beta_eq` is the recursion.
* `P`, `infected`: the law of the number of infected persons in a household, the solution of the
  system (2.5), and its mean divided by `n`, as in (2.4). `P_eq` is the system.
* `RU`, `RDI`: the two threshold parameters after vaccination and after the first epidemic.
* `IsVaccineLevel`, `IsDiseaseLevel`: the two herd immunity levels.
* `one_sign_change`: the inequality for sequences, the heart of the proof.
* `beta_pos`: `β_k > 0` for every strictly decreasing `φ` with `φ_0 = 1`.
* `RU_add_gap_le_RDI`: `R_U < R_DI` with an explicit gap.
* `herd_immunity`: the conjecture. `levels_exist`: the levels exist if `R_* > 1`.

**Not in this file:** that the formulas (2.2), (2.4), (2.5), (3.1) describe an epidemic. They are
definitions here. No random graph, no susceptibility set and no limit of large populations occurs.
-/

open Finset
noncomputable section
namespace HouseholdHerdImmunity

/-! ## 1. One change of sign: an inequality for sequences -/

lemma exp_neg_lt {t : ℝ} (ht : 0 < t) : Real.exp (-t) < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 ht)

/-- `(1 - e⁻ᵐ)/m` decreases. -/
lemma chord {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * (1 - Real.exp (-y)) ≤ y * (1 - Real.exp (-x)) := by
  have hy : 0 < y := hx.trans_le hxy
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-y))
    (sub_nonneg.2 ((div_le_one hy).2 hxy)) (div_nonneg hx.le hy.le) (by ring)
  have e : (1 - x / y) • (0 : ℝ) + (x / y) • (-y) = -x := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  simp only [smul_eq_mul, Real.exp_zero, mul_one] at h
  have h2 := mul_le_mul_of_nonneg_left h hy.le
  have e2 : y * (1 - x / y + x / y * Real.exp (-y)) = y - x + x * Real.exp (-y) := by
    field_simp
  linarith

/-- `m²/(1 - π e⁻ᵐ)` increases. -/
lemma slope_mono {p x y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 < x) (hxy : x ≤ y) :
    x ^ 2 / (1 - p * Real.exp (-x)) ≤ y ^ 2 / (1 - p * Real.exp (-y)) := by
  have hy : 0 < y := hx.trans_le hxy
  have pos : ∀ t : ℝ, 0 < t → 0 < 1 - p * Real.exp (-t) := fun t ht => by
    have := exp_neg_lt ht
    nlinarith [Real.exp_pos (-t)]
  rw [div_le_div_iff₀ (pos x hx) (pos y hy)]
  have h := chord hx hxy
  have hex : 0 ≤ 1 - Real.exp (-x) := by
    have := exp_neg_lt hx; linarith
  have h1 : x * (x * (1 - Real.exp (-y))) ≤ y * (y * (1 - Real.exp (-x))) :=
    (mul_le_mul_of_nonneg_left h hx.le).trans
      (mul_le_mul_of_nonneg_right hxy (mul_nonneg hy.le hex))
  have h2 : x ^ 2 * (1 - p) ≤ y ^ 2 * (1 - p) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hxy 2) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le]

/-- The function that decides the sign: `G(x) = ln ((e^(L x/(N-x)) - q)/(1-q))`. -/
def G (N L q x : ℝ) : ℝ := Real.log (Real.exp (L * x / (N - x)) - q) - Real.log (1 - q)

lemma G_convex {N L q : ℝ} (hN : 0 < N) (hL : 0 < L) (hq : 0 < q) (hp : q * Real.exp L < 1) :
    ConvexOn ℝ (Set.Ico 0 N) (G N L q) := by
  have hq1 : q < 1 := by nlinarith [Real.one_lt_exp_iff.2 hL]
  have pos : ∀ x ∈ Set.Ico 0 N, 0 < Real.exp (L * x / (N - x)) - q := fun x hx => by
    have : 0 ≤ L * x / (N - x) := div_nonneg (mul_nonneg hL.le hx.1) (sub_nonneg.2 hx.2.le)
    have := Real.one_le_exp this
    linarith
  have der : ∀ x ∈ Set.Ico 0 N, HasDerivAt (G N L q)
      ((L * N / (N - x)) ^ 2 / (1 - q * Real.exp L * Real.exp (-(L * N / (N - x)))) / (L * N)) x := by
    intro x hx
    have hx' : N - x ≠ 0 := (sub_pos.2 hx.2).ne'
    have hu : HasDerivAt (fun x => L * x / (N - x)) (L * N / (N - x) ^ 2) x := by
      have := ((hasDerivAt_id x).const_mul L).div ((hasDerivAt_id x).const_sub N) hx'
      exact this.congr_deriv (by simp only [id]; ring)
    have h := ((hu.exp.sub_const q).log (pos x hx).ne').sub_const (Real.log (1 - q))
    refine HasDerivAt.congr_deriv (f := G N L q) h ?_
    have e : q * Real.exp L * Real.exp (-(L * N / (N - x))) = q * Real.exp (-(L * x / (N - x))) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
    rw [e]
    have hE := Real.exp_pos (L * x / (N - x))
    have hne := (pos x hx).ne'
    have e3 : 1 - q * Real.exp (-(L * x / (N - x))) =
        (Real.exp (L * x / (N - x)) - q) / Real.exp (L * x / (N - x)) := by
      rw [Real.exp_neg]; field_simp
    rw [e3]
    field_simp
  refine MonotoneOn.convexOn_of_deriv (convex_Ico 0 N)
    (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    (fun x hx => (der x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  have hx := interior_subset hx
  have hy := interior_subset hy
  rw [(der x hx).deriv, (der y hy).deriv]
  have h1 : 0 < N - x := sub_pos.2 hx.2
  have h2 : 0 < N - y := sub_pos.2 hy.2
  have hLN := mul_pos hL hN
  exact div_le_div_of_nonneg_right (slope_mono (mul_pos hq (Real.exp_pos L)) hp (div_pos hLN h1)
    (div_le_div_of_nonneg_left hLN.le h2 (by linarith))) hLN.le

/-- `G(x)/x` increases. -/
lemma G_star {N L q x y : ℝ} (hN : 0 < N) (hL : 0 < L) (hq : 0 < q) (hp : q * Real.exp L < 1)
    (hx : 0 < x) (hxy : x < y) (hy : y < N) : y * G N L q x ≤ x * G N L q y := by
  have hy0 := hx.trans hxy
  have h := (G_convex hN hL hq hp).2 ⟨le_rfl, hN⟩ ⟨hy0.le, hy⟩
    (sub_nonneg.2 ((div_le_one hy0).2 hxy.le)) (div_nonneg hx.le hy0.le) (by ring)
  have e : (1 - x / y) • (0 : ℝ) + (x / y) • y = x := by
    simp only [smul_eq_mul]; field_simp; ring
  have g0 : G N L q 0 = 0 := by simp [G]
  rw [e, g0] at h
  simp only [smul_eq_mul, mul_zero, zero_add] at h
  have := mul_le_mul_of_nonneg_left h hy0.le
  have e2 : y * (x / y * G N L q y) = x * G N L q y := by field_simp
  linarith

/-- `d_k ≥ 0` in terms of `G`. -/
lemma d_iff {n k : ℕ} (hk : k < n) {p q f : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (hf : 0 < f) : q ^ k * (1 - q + q * f) ^ (n - k) ≤ f ^ (n - k) * p ^ k ↔
      -Real.log f ≤ G n (Real.log (p / q)) q k := by
  have hp0 := hq.trans hqp
  have hkn : (0 : ℝ) < n - k := sub_pos.2 (by exact_mod_cast hk)
  have hm : ((n - k : ℕ) : ℝ) = n - k := by push_cast [hk.le]; ring
  have h1q : 0 < 1 - q := by linarith
  have hb : 0 < 1 - q + q * f := by positivity
  have hL : 0 < Real.log (p / q) := Real.log_pos ((one_lt_div hq).2 hqp)
  set u := Real.log (p / q) * k / (n - k) with hu
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hL.le (Nat.cast_nonneg k)) hkn.le
  have hE : 0 < Real.exp u - q := by linarith [Real.one_le_exp hu0]
  have l1 : q ^ k * (1 - q + q * f) ^ (n - k) ≤ f ^ (n - k) * p ^ k ↔
      Real.log (1 - q + q * f) - Real.log f ≤ u := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, hm, hu, le_div_iff₀ hkn, Real.log_div hp0.ne' hq.ne']
    constructor <;> intro h <;> linarith
  rw [l1, ← Real.log_div hb.ne' hf.ne', Real.log_le_iff_le_exp (by positivity)]
  have l2 : -Real.log f ≤ G n (Real.log (p / q)) q k ↔ (1 - q) / f ≤ Real.exp u - q := by
    rw [G, ← hu, ← Real.log_div hE.ne' h1q.ne', ← Real.log_inv,
      Real.log_le_log_iff (by positivity) (by positivity), le_div_iff₀ h1q]
    rw [show f⁻¹ * (1 - q) = (1 - q) / f by field_simp]
  rw [l2, show (1 - q + q * f) / f = (1 - q) / f + q by field_simp]
  constructor <;> intro h <;> linarith

/-- The inequality for sequences. The sums run over `k = 1, …, n`. The weights `w k` and the numbers
`φ k` are positive, and `φ_j^(1/j) ≤ φ_k^(1/k)` for `j < k < n` (written without roots). The number
`q` is at most the first weighted mean divided by `∑ w_k φ_k^(n-k)`, and the second weighted mean
belongs to `q`. Then the second moments differ by at least `w_n (p^n - q^n) > 0`. -/
theorem one_sign_change {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {w φ : ℕ → ℝ} (hw : ∀ k ∈ Icc 1 n, 0 < w k) (hφ : ∀ k ∈ Icc 1 n, 0 < φ k)
    (hly : ∀ j k, 1 ≤ j → j < k → k < n → φ j ^ k ≤ φ k ^ j)
    (hq0 : 0 < q)
    (hq : q * ∑ k ∈ Icc 1 n, w k * φ k ^ (n - k) ≤ ∑ k ∈ Icc 1 n, w k * (φ k ^ (n - k) * p ^ k))
    (hmean : ∑ k ∈ Icc 1 n, w k * (q ^ k * (1 - q + q * φ k) ^ (n - k)) =
      q * ∑ k ∈ Icc 1 n, w k * φ k ^ (n - k)) :
    q < p ∧ ∑ k ∈ Icc 1 n, k * (w k * (q ^ k * (1 - q + q * φ k) ^ (n - k))) +
      w n * (p ^ n - q ^ n) ≤ ∑ k ∈ Icc 1 n, k * (w k * (φ k ^ (n - k) * p ^ k)) := by
  have hnn : n ∈ Icc 1 n := mem_Icc.2 ⟨by omega, le_rfl⟩
  have pos : ∀ k ∈ Icc 1 n, 0 < w k * φ k ^ (n - k) := fun k hk =>
    mul_pos (hw k hk) (pow_pos (hφ k hk) _)
  have S0 : 0 < ∑ k ∈ Icc 1 n, w k * φ k ^ (n - k) := sum_pos pos ⟨n, hnn⟩
  have hqp : q < p := by
    have : ∑ k ∈ Icc 1 n, w k * (φ k ^ (n - k) * p ^ k) <
        p * ∑ k ∈ Icc 1 n, w k * φ k ^ (n - k) := by
      rw [mul_sum]
      refine sum_lt_sum (fun k hk => ?_) ⟨n, hnn, ?_⟩
      · have := pow_le_of_le_one hp0.le hp1.le (by have := (mem_Icc.1 hk).1; omega : k ≠ 0)
        nlinarith [pos k hk]
      · have : p ^ n < p := pow_lt_self_of_lt_one₀ hp0 hp1 (by omega)
        nlinarith [pos n hnn]
    exact lt_of_mul_lt_mul_right (hq.trans_lt this) S0.le
  refine ⟨hqp, ?_⟩
  set d : ℕ → ℝ := fun k => φ k ^ (n - k) * p ^ k - q ^ k * (1 - q + q * φ k) ^ (n - k) with hd
  have dn' : d n = p ^ n - q ^ n := by
    simp only [hd, Nat.sub_self, pow_zero, one_mul, mul_one]
  have dn : 0 < d n := by
    rw [dn']; exact sub_pos.2 (pow_lt_pow_left₀ hqp hq0.le (by omega))
  have hL : 0 < Real.log (p / q) := Real.log_pos ((one_lt_div hq0).2 hqp)
  have hpe : q * Real.exp (Real.log (p / q)) < 1 := by
    rw [Real.exp_log (div_pos hp0 hq0)]; field_simp; exact hp1
  -- Step 2: once `d` is nonnegative, it stays nonnegative.
  have step : ∀ j ∈ Icc 1 n, ∀ k ∈ Icc 1 n, j < k → 0 ≤ d j → 0 ≤ d k := by
    intro j hj k hk hjk h
    rcases (mem_Icc.1 hk).2.eq_or_lt with rfl | hkn
    · exact dn.le
    have hj1 := (mem_Icc.1 hj).1
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have a := (d_iff (hjk.trans hkn) hq0 hqp hp1 (hφ j hj)).1 (sub_nonneg.1 h)
    refine sub_nonneg.2 ((d_iff hkn hq0 hqp hp1 (hφ k hk)).2 ?_)
    have b := G_star (N := n) (by exact_mod_cast (by omega : 0 < n)) hL hq0 hpe hj0
      (by exact_mod_cast hjk : (j : ℝ) < k) (by exact_mod_cast hkn)
    have c := Real.log_le_log (pow_pos (hφ j hj) k) (hly j k hj1 hjk hkn)
    rw [Real.log_pow, Real.log_pow] at c
    have a' := mul_le_mul_of_nonneg_left a hk0.le
    exact le_of_mul_le_mul_left (by linarith) hj0
  -- Step 4: the comparison.
  have ex : ∃ k, k ∈ Icc 1 n ∧ 0 ≤ d k := ⟨n, hnn, dn.le⟩
  classical
  set m := Nat.find ex with hm
  obtain ⟨hmI, hmd⟩ : m ∈ Icc 1 n ∧ 0 ≤ d m := Nat.find_spec ex
  have below : ∀ k ∈ Icc 1 n, k < m → d k < 0 := fun k hk hkm => by
    by_contra h; exact Nat.find_min ex hkm ⟨hk, not_lt.1 h⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hmI).1
  have mn : (m : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hmI).2
  have zero : 0 ≤ ((m : ℝ) - 1) * ∑ k ∈ Icc 1 n, w k * d k := by
    refine mul_nonneg (by linarith) ?_
    simp only [hd, mul_sub, sum_sub_distrib]; linarith
  -- Every term of `∑ (k - m + 1) w_k d_k` is nonnegative; keep the one with `k = n`.
  have key : w n * d n ≤ ∑ k ∈ Icc 1 n, ((k : ℝ) - (m - 1)) * (w k * d k) := by
    have nonneg : ∀ k ∈ Icc 1 n, 0 ≤ ((k : ℝ) - (m - 1)) * (w k * d k) := by
      intro k hk
      rcases lt_or_ge k m with h | h
      · have h' : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (mul_neg_of_pos_of_neg (hw k hk) (below k hk h)).le
      · have h' : (m : ℝ) ≤ k := by exact_mod_cast h
        have hdk : 0 ≤ d k := by
          rcases h.eq_or_lt with h | h
          · rw [← h]; exact hmd
          · exact step m hmI k hk h hmd
        exact mul_nonneg (by linarith) (mul_nonneg (hw k hk).le hdk)
    refine le_trans ?_ (single_le_sum nonneg hnn)
    have := mul_pos (hw n hnn) dn
    nlinarith
  have split : ∑ k ∈ Icc 1 n, ((k : ℝ) - (m - 1)) * (w k * d k) =
      ∑ k ∈ Icc 1 n, k * (w k * d k) - (m - 1) * ∑ k ∈ Icc 1 n, w k * d k := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [split, dn'] at key
  have key := key.trans (sub_le_self _ zero)
  simp only [hd, mul_sub, sum_sub_distrib] at key
  linarith

/-! ## 2. The formulas of the source -/

/-- `β_k`, the recursion after (2.2): `∑_{i=1}^k C(k,i) β_i φ_i^(k-i) = k`; see `beta_eq`.
(The term `i = 0` vanishes, since `β_0 = 0`.) -/
def beta (φ : ℕ → ℝ) : ℕ → ℝ
  | k => k - ∑ i : Fin k, k.choose i * beta φ i * φ i ^ (k - i)

/-- `μ_n`, formula (2.2): the mean size of an outbreak in a household of `n` persons. -/
def mu (φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  n - ∑ k ∈ range n, (n - 1).choose k * beta φ k * φ k ^ (n - k)

/-- `P_{n,v}`, the system (2.5): the probability that `v` of `n` persons are infected if everybody
escapes infection from outside with probability `p`; see `P_eq`. -/
def P (φ : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℕ → ℝ
  | v => φ (n - v) ^ v * p ^ (n - v) * (n.choose v -
      ∑ i : Fin v, (n - i).choose (v - i) * (P φ p n i / (φ (n - v) ^ (i : ℕ) * p ^ (n - v))))

/-- `R_U(z)`, formula (3.1) for one household size, with `c = λ_G E T`. -/
def RU (φ : ℕ → ℝ) (c : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ v ∈ range (n + 1), n.choose v * z ^ v * (1 - z) ^ (n - v) *
    (((n - v : ℕ) : ℝ) / n * mu φ (n - v) * c)

/-- `R_DI`, the proof of Theorem 4.11, as a function of `p`. -/
def RDI (φ : ℕ → ℝ) (c : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  ∑ v ∈ range (n + 1), P φ p n v * (((n - v : ℕ) : ℝ) / n * mu φ (n - v) * c)

/-- The fraction of the population that the first epidemic infects, formula (2.4). -/
def infected (φ : ℕ → ℝ) (n : ℕ) (p : ℝ) : ℝ := (∑ v ∈ range (n + 1), v * P φ p n v) / n

lemma beta_zero (φ : ℕ → ℝ) : beta φ 0 = 0 := by rw [beta]; simp

/-- The recursion for `β` as it stands in the source. -/
theorem beta_eq (φ : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (k + 1), k.choose i * beta φ i * φ i ^ (k - i) = k := by
  rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range
    (fun i => (k.choose i : ℝ) * beta φ i * φ i ^ (k - i)) k]
  conv_lhs => rw [beta.eq_1 φ k]
  simp

/-- The system (2.5) as it stands in the source. -/
theorem P_eq {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k) {p : ℝ} (hp : 0 < p) (n v : ℕ) :
    ∑ i ∈ range (v + 1), (n - i).choose (v - i) *
      (P φ p n i / (φ (n - v) ^ i * p ^ (n - v))) = n.choose v := by
  rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range
    (fun i => ((n - i).choose (v - i) : ℝ) * (P φ p n i / (φ (n - v) ^ i * p ^ (n - v)))) v]
  have h : φ (n - v) ^ v * p ^ (n - v) ≠ 0 := (mul_pos (pow_pos (hφ _) _) (pow_pos hp _)).ne'
  conv_lhs => rw [P.eq_1 φ p n v]
  rw [mul_div_cancel_left₀ _ h]
  simp

/-! ## 3. The weights are positive -/

/-- `Q a b r`: everybody of `r` further persons can reach the set, if `a + b` persons are in it and
the last `b` of them came in the last step (without normalization). -/
def Q (φ : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | _, _, 0 => 1
  | a, b, r + 1 => ∑ i ∈ range (r + 1),
      (r + 1).choose (i + 1) * (φ a - φ (a + b)) ^ (i + 1) * Q φ (a + b) (i + 1) (r - i)
termination_by _ _ r => r
decreasing_by omega

lemma Q_pos {φ : ℕ → ℝ} (h : StrictAnti φ) (r : ℕ) : ∀ a b, 1 ≤ b → 0 < Q φ a b r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro a b hb
    cases r with
    | zero => rw [Q]; exact one_pos
    | succ r =>
      rw [Q]
      refine sum_pos (fun i hi => ?_) ⟨0, by simp⟩
      have h1 : 0 < φ a - φ (a + b) := sub_pos.2 (h (by omega))
      have h2 : 0 < (r + 1).choose (i + 1) := Nat.choose_pos (by have := mem_range.1 hi; omega)
      exact mul_pos (mul_pos (by exact_mod_cast h2) (pow_pos h1 _)) (ih _ (by omega) _ _ (by omega))

lemma Q_sum (φ : ℕ → ℝ) (r : ℕ) : ∀ a b,
    ∑ j ∈ range (r + 1), r.choose j * Q φ a b j * φ (a + b + j) ^ (r - j) = φ a ^ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro a b
    cases r with
    | zero => simp [Q]
    | succ r =>
      obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℝ, ∀ k t, F k t = ((r + 1).choose (k + 1) : ℝ) * (φ a - φ (a + b)) ^ (k + 1) *
            (((r - k).choose t : ℝ) * Q φ (a + b) (k + 1) t *
              φ (a + b + (k + 1) + t) ^ (r - k - t)) := ⟨_, fun _ _ => rfl⟩
      rw [sum_range_succ']
      have e1 : ∀ m ∈ range (r + 1), ((r + 1).choose (m + 1) : ℝ) * Q φ a b (m + 1) *
          φ (a + b + (m + 1)) ^ (r + 1 - (m + 1)) = ∑ k ∈ range (m + 1),
          F k (m - k) := by
        intro m hm
        rw [Q, mul_sum, sum_mul]
        refine sum_congr rfl fun k hk => ?_
        have hm := mem_range.1 hm
        have hk := mem_range.1 hk
        have c := Nat.choose_mul (n := r + 1) (k := m + 1) (s := k + 1) (by omega)
        have c' : ((r + 1).choose (m + 1) : ℝ) * (m + 1).choose (k + 1) =
            (r + 1).choose (k + 1) * (r - k).choose (m - k) := by
          rw [show r - k = r + 1 - (k + 1) by omega, show m - k = m + 1 - (k + 1) by omega]
          exact_mod_cast c
        rw [hF, show a + b + (k + 1) + (m - k) = a + b + (m + 1) by omega,
          show r - k - (m - k) = r + 1 - (m + 1) by omega]
        linear_combination ((φ a - φ (a + b)) ^ (k + 1) * Q φ (a + b) (k + 1) (m - k) *
          φ (a + b + (m + 1)) ^ (r + 1 - (m + 1))) * c'
      rw [sum_congr rfl e1, sum_range_diag_flip]
      have e2 : ∀ m ∈ range (r + 1), ∑ k ∈ range (r + 1 - m),
          F m k =
          (φ a - φ (a + b)) ^ (m + 1) * φ (a + b) ^ (r + 1 - (m + 1)) *
            (r + 1).choose (m + 1) := by
        intro m hm
        have hm := mem_range.1 hm
        simp only [hF]
        rw [← mul_sum, show r + 1 - m = r - m + 1 by omega, ih (r - m) (by omega),
          show r + 1 - (m + 1) = r - m by omega]
        ring
      rw [sum_congr rfl e2]
      have b := add_pow (φ a - φ (a + b)) (φ (a + b)) (r + 1)
      rw [sum_range_succ', sub_add_cancel] at b
      rw [b]
      simp [Q]

lemma beta_succ {φ : ℕ → ℝ} (h0 : φ 0 = 1) (k : ℕ) : beta φ (k + 1) = (k + 1) * Q φ 0 1 k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 := beta_eq φ (k + 1)
    have h2 := Q_sum φ k 0 1
    rw [h0, one_pow] at h2
    rw [sum_range_succ', beta_zero, mul_zero, zero_mul, add_zero, sum_range_succ] at h1
    rw [sum_range_succ] at h2
    have e : ∑ i ∈ range k, ((k + 1).choose (i + 1) : ℝ) * beta φ (i + 1) *
        φ (i + 1) ^ (k + 1 - (i + 1)) =
        (k + 1) * ∑ i ∈ range k, k.choose i * Q φ 0 1 i * φ (0 + 1 + i) ^ (k - i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [ih i (mem_range.1 hi), show 0 + 1 + i = i + 1 by omega,
        show k + 1 - (i + 1) = k - i by omega]
      have c : ((k : ℝ) + 1) * k.choose i = (k + 1).choose (i + 1) * (i + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq k i
      linear_combination (-(Q φ 0 1 i * φ (i + 1) ^ (k - i))) * c
    rw [e] at h1
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at h1 h2
    push_cast at h1
    linear_combination h1 - ((k : ℝ) + 1) * h2

/-- The weights are positive if `φ` decreases strictly. -/
theorem beta_pos {φ : ℕ → ℝ} (h0 : φ 0 = 1) (h : StrictAnti φ) {k : ℕ} (hk : 1 ≤ k) :
    0 < beta φ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [beta_succ h0]
  exact mul_pos (by positivity) (Q_pos h j 0 1 le_rfl)

/-! ## 4. Expansions in the same weights

`s = ∑ β_k C(s,k) φ_k^(s-k)` and `s μ_s = ∑ k β_k C(s,k) φ_k^(s-k)`. -/

lemma s_expand (φ : ℕ → ℝ) {s N : ℕ} (h : s ≤ N) :
    ∑ k ∈ range (N + 1), beta φ k * (s.choose k * φ k ^ (s - k)) = s := by
  rw [← beta_eq φ s]
  symm
  refine (sum_congr rfl fun k _ => by ring).trans (sum_subset (range_mono (by omega)) ?_)
  intro k _ hk
  rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]; simp

lemma smu_expand (φ : ℕ → ℝ) {s N : ℕ} (h : s ≤ N) :
    ∑ k ∈ range (N + 1), k * (beta φ k * (s.choose k * φ k ^ (s - k))) = s * mu φ s := by
  have red : ∑ k ∈ range (N + 1), (k : ℝ) * (beta φ k * (s.choose k * φ k ^ (s - k))) =
      ∑ k ∈ range (s + 1), (k : ℝ) * (beta φ k * (s.choose k * φ k ^ (s - k))) := by
    symm
    refine sum_subset (range_mono (by omega)) ?_
    intro k _ hk
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]; simp
  rw [red]
  cases s with
  | zero => simp
  | succ s =>
    have h1 := s_expand φ (le_refl (s + 1))
    rw [sum_range_succ] at h1 ⊢
    have e : ((s + 1 : ℕ) : ℝ) * ∑ k ∈ range (s + 1), (s + 1 - 1).choose k * beta φ k *
        φ k ^ (s + 1 - k) = ((s + 1 : ℕ) : ℝ) * ∑ k ∈ range (s + 1), beta φ k *
        ((s + 1).choose k * φ k ^ (s + 1 - k)) - ∑ k ∈ range (s + 1), (k : ℝ) * (beta φ k *
        ((s + 1).choose k * φ k ^ (s + 1 - k))) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.1 hk
      have c : (s.choose k : ℝ) * (s + 1) = (s + 1).choose k * (s + 1 - k) := by
        have := Nat.choose_mul_succ_eq s k
        have h2 : ((s + 1 - k : ℕ) : ℝ) = s + 1 - k := by push_cast [hk.le]; ring
        rw [← h2]; exact_mod_cast this
      push_cast
      linear_combination (beta φ k * φ k ^ (s + 1 - k)) * c
    rw [mu, mul_sub, e]
    linear_combination ((s + 1 : ℕ) : ℝ) * h1

/-- The mean of `C(S,k) φ_k^(S-k)` over the survivors `S` of the first epidemic. -/
lemma mean_P {φ : ℕ → ℝ} (hφ : ∀ k, 0 < φ k) {p : ℝ} (hp : 0 < p) {n k : ℕ} (hk : k ≤ n) :
    ∑ v ∈ range (n + 1), P φ p n v * ((n - v).choose k * φ k ^ (n - v - k)) =
      n.choose k * (φ k ^ (n - k) * p ^ k) := by
  have h := P_eq hφ hp n (n - k)
  rw [show n - (n - k) = k by omega, Nat.choose_symm hk] at h
  rw [← h, sum_mul]
  symm
  refine (sum_congr rfl fun i hi => ?_).trans (sum_subset (range_mono (by omega : n - k + 1 ≤ n + 1)) ?_)
  · have hi := mem_range.1 hi
    have c : (n - i).choose (n - k - i) = (n - i).choose k := by
      rw [show n - k - i = n - i - k by omega]; exact Nat.choose_symm (by omega)
    have e : φ k ^ (n - k) = φ k ^ i * φ k ^ (n - i - k) := by
      rw [← pow_add]; congr 1; omega
    have h1 := (pow_pos (hφ k) i).ne'
    have h2 := (pow_pos hp k).ne'
    rw [c, e]; field_simp
  · intro v hv' hv
    have hv' := mem_range.1 hv'
    have hv : n - k + 1 ≤ v := by simpa using hv
    rw [Nat.choose_eq_zero_of_lt (by omega : n - v < k)]; simp

/-- The same mean over a binomial number `B` of susceptible persons. -/
lemma mean_binomial (φ : ℕ → ℝ) (z : ℝ) {n k : ℕ} (hk : k ≤ n) :
    ∑ v ∈ range (n + 1), n.choose v * z ^ v * (1 - z) ^ (n - v) *
      ((n - v).choose k * φ k ^ (n - v - k)) =
      n.choose k * ((1 - z) ^ k * (1 - (1 - z) + (1 - z) * φ k) ^ (n - k)) := by
  rw [sub_sub_cancel, add_pow, mul_sum, mul_sum]
  symm
  refine (sum_congr rfl fun v hv => ?_).trans (sum_subset (range_mono (by omega : n - k + 1 ≤ n + 1)) ?_)
  · have hv := mem_range.1 hv
    have c : (n.choose v : ℝ) * (n - v).choose k = n.choose k * (n - k).choose v := by
      have h1 := Nat.choose_mul (n := n) (k := v + k) (s := v) (by omega)
      have h2 := Nat.choose_mul (n := n) (k := v + k) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left] at h1
      rw [Nat.add_sub_cancel] at h2
      rw [Nat.choose_symm_add] at h1
      exact_mod_cast h1.symm.trans h2
    have e : (1 - z) ^ (n - v) = (1 - z) ^ k * (1 - z) ^ (n - k - v) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_pow, e, show n - v - k = n - k - v by omega]
    linear_combination (-(z ^ v * (1 - z) ^ k * (1 - z) ^ (n - k - v) * φ k ^ (n - k - v))) * c
  · intro v hv' hv
    have hv' := mem_range.1 hv'
    have hv : n - k + 1 ≤ v := by simpa using hv
    rw [Nat.choose_eq_zero_of_lt (by omega : n - v < k)]; simp

/-- The change of the order of summation. -/
lemma swap (φ : ℕ → ℝ) {n : ℕ} (x A : ℕ → ℝ)
    (h : ∀ k ≤ n, ∑ v ∈ range (n + 1), x v * ((n - v).choose k * φ k ^ (n - v - k)) = A k) :
    ∑ v ∈ range (n + 1), x v * ((n - v : ℕ) : ℝ) = ∑ k ∈ range (n + 1), beta φ k * A k ∧
    ∑ v ∈ range (n + 1), x v * (((n - v : ℕ) : ℝ) * mu φ (n - v)) =
      ∑ k ∈ range (n + 1), k * (beta φ k * A k) := by
  constructor
  · rw [sum_congr rfl fun v _ => by rw [← s_expand φ (Nat.sub_le n v), mul_sum], sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← h k (by have := mem_range.1 hk; omega), mul_sum]
    exact sum_congr rfl fun v _ => by ring
  · rw [sum_congr rfl fun v _ => by rw [← smu_expand φ (Nat.sub_le n v), mul_sum], sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← h k (by have := mem_range.1 hk; omega), mul_sum, mul_sum]
    exact sum_congr rfl fun v _ => by ring

lemma to_Icc {n : ℕ} (g : ℕ → ℝ) (h : g 0 = 0) :
    ∑ k ∈ range (n + 1), g k = ∑ k ∈ Icc 1 n, g k := by
  symm
  refine sum_subset (fun k hk => ?_) fun k hk hk' => ?_
  · have := mem_Icc.1 hk; exact mem_range.2 (by omega)
  · have h1 := mem_range.1 hk
    have : k = 0 := by by_contra h2; exact hk' (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [this, h]

/-! ## 5. One household -/

/-- What is used of the numbers `φ_k = E e^(-λ_L k T)`. -/
structure Admissible (φ : ℕ → ℝ) : Prop where
  zero : φ 0 = 1
  pos : ∀ k, 0 < φ k
  anti : StrictAnti φ
  lyapunov : ∀ j k, 1 ≤ j → j < k → φ j ^ k ≤ φ k ^ j

variable {φ : ℕ → ℝ}

lemma sum_P (h : Admissible φ) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ∑ v ∈ range (n + 1), P φ p n v = 1 := by
  have := mean_P h.pos hp (Nat.zero_le n)
  simpa [h.zero] using this

/-- `R_DI` in the weights `β_k C(n,k)`. -/
lemma RDI_eq (h : Admissible φ) (c : ℝ) (n : ℕ) {p : ℝ} (hp : 0 < p) :
    RDI φ c n p = c / n * ∑ k ∈ Icc 1 n, k * (beta φ k * n.choose k * (φ k ^ (n - k) * p ^ k)) := by
  have h2 := (swap φ (n := n) (fun v => P φ p n v) _ fun k hk => mean_P h.pos hp hk).2
  rw [← to_Icc (fun k => (k : ℝ) * (beta φ k * n.choose k * (φ k ^ (n - k) * p ^ k))) (by simp)]
  simp only [mul_assoc (beta φ _)]
  rw [← h2, RDI, mul_sum]
  exact sum_congr rfl fun v _ => by ring

/-- `R_U` in the same weights. -/
lemma RU_eq (φ : ℕ → ℝ) (c : ℝ) (n : ℕ) (z : ℝ) :
    RU φ c n z = c / n * ∑ k ∈ Icc 1 n, k * (beta φ k * n.choose k *
      ((1 - z) ^ k * (1 - (1 - z) + (1 - z) * φ k) ^ (n - k))) := by
  have h2 := (swap φ (n := n) (fun v => n.choose v * z ^ v * (1 - z) ^ (n - v)) _
    fun k hk => mean_binomial φ z hk).2
  rw [← to_Icc (fun k => (k : ℝ) * (beta φ k * n.choose k *
    ((1 - z) ^ k * (1 - (1 - z) + (1 - z) * φ k) ^ (n - k)))) (by simp)]
  simp only [mul_assoc (beta φ _)]
  rw [← h2, RU, mul_sum]
  exact sum_congr rfl fun v _ => by ring

/-- The first weighted sum: `n = ∑ w_k φ_k^(n-k)`. -/
lemma mean_n (φ : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, beta φ k * n.choose k * φ k ^ (n - k) = n := by
  rw [← to_Icc (fun k => beta φ k * n.choose k * φ k ^ (n - k)) (by simp [beta_zero]),
    ← s_expand φ (le_refl n)]
  exact sum_congr rfl fun k _ => by ring

/-- The mean of `S`. -/
lemma mean_S (h : Admissible φ) {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) :
    ∑ k ∈ Icc 1 n, beta φ k * n.choose k * (φ k ^ (n - k) * p ^ k) =
      (1 - infected φ n p) * n := by
  have h1 := (swap φ (n := n) (fun v => P φ p n v) _ fun k hk => mean_P h.pos hp hk).1
  rw [← to_Icc (fun k => beta φ k * n.choose k * (φ k ^ (n - k) * p ^ k)) (by simp [beta_zero]),
    sum_congr rfl fun k _ => by rw [mul_assoc (beta φ k)], ← h1]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : ∑ v ∈ range (n + 1), P φ p n v * ((n - v : ℕ) : ℝ) =
      n * ∑ v ∈ range (n + 1), P φ p n v - ∑ v ∈ range (n + 1), v * P φ p n v := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    have hv : v ≤ n := by have := mem_range.1 hv; omega
    push_cast [hv]; ring
  rw [e, sum_P h hp, infected]
  field_simp

/-- The mean of `B`. -/
lemma mean_B (φ : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (q : ℝ) :
    ∑ k ∈ Icc 1 n, beta φ k * n.choose k * (q ^ k * (1 - q + q * φ k) ^ (n - k)) = q * n := by
  have h1 := (swap φ (n := n) (fun v => n.choose v * (1 - q) ^ v * (1 - (1 - q)) ^ (n - v)) _
    fun k hk => mean_binomial φ (1 - q) hk).1
  have h2 := mean_binomial (fun _ => 1) (1 - q) (Nat.succ_le_of_lt hn : 1 ≤ n)
  rw [← to_Icc (fun k => beta φ k * n.choose k * (q ^ k * (1 - q + q * φ k) ^ (n - k)))
    (by simp [beta_zero])]
  simp only [sub_sub_cancel] at h1 h2
  rw [sum_congr rfl fun k _ => by rw [mul_assoc (beta φ k)], ← h1]
  simp only [Nat.choose_one_right, one_pow, mul_one, pow_one, sub_add_cancel] at h2
  rw [h2]; ring

/-- The inequality for one household size, with an explicit gap. If a fraction `z` is vaccinated at
random, and `z` is at least the fraction that the first epidemic infects, then `R_U(z) < R_DI`.
The difference is at least `(c/n) β_n (p^n - (1-z)^n)`. -/
theorem RU_add_gap_le_RDI (h : Admissible φ) {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ} (hz : infected φ n p ≤ z) (hz1 : z ≤ 1) :
    1 - z < p ∧ RU φ c n z + c / n * (beta φ n * (p ^ n - (1 - z) ^ n)) ≤ RDI φ c n p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hw : ∀ k ∈ Icc 1 n, 0 < beta φ k * n.choose k := fun k hk =>
    mul_pos (beta_pos h.zero h.anti (mem_Icc.1 hk).1)
      (by exact_mod_cast Nat.choose_pos (mem_Icc.1 hk).2)
  have hnn : n ∈ Icc 1 n := mem_Icc.2 ⟨by omega, le_rfl⟩
  rw [RU_eq, RDI_eq h c n hp0, ← mul_add]
  rcases hz1.eq_or_lt with rfl | hz1
  · refine ⟨by simpa using hp0, mul_le_mul_of_nonneg_left ?_ (div_pos hc hn0).le⟩
    have h0 : ∑ k ∈ Icc 1 n, (k : ℝ) * (beta φ k * n.choose k *
        ((1 - 1 : ℝ) ^ k * (1 - (1 - 1) + (1 - 1) * φ k) ^ (n - k))) = 0 :=
      sum_eq_zero fun k hk => by
        rw [sub_self, zero_pow (by have := (mem_Icc.1 hk).1; omega)]; ring
    rw [h0, zero_add, sub_self, zero_pow (by omega), sub_zero]
    refine le_trans ?_ (single_le_sum (fun k hk => ?_) hnn)
    · have := mul_pos (hw n hnn) (pow_pos hp0 n)
      simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, one_mul] at this ⊢
      nlinarith
    · exact mul_nonneg (Nat.cast_nonneg k)
        (mul_pos (hw k hk) (mul_pos (pow_pos (h.pos k) _) (pow_pos hp0 k))).le
  · obtain ⟨h1, h2⟩ := one_sign_change hn hp0 hp1 hw (fun k _ => h.pos k)
      (fun j k hj hjk _ => h.lyapunov j k hj hjk) (sub_pos.2 hz1)
      (by rw [mean_n, mean_S h (by omega) hp0]
          exact mul_le_mul_of_nonneg_right (by linarith) hn0.le)
      (by rw [mean_n, mean_B φ (by omega)])
    refine ⟨h1, mul_le_mul_of_nonneg_left ?_ (div_pos hc hn0).le⟩
    simpa only [Nat.choose_self, Nat.cast_one, mul_one] using h2

theorem RU_lt_RDI (h : Admissible φ) {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ} (hz : infected φ n p ≤ z) (hz1 : z ≤ 1) :
    RU φ c n z < RDI φ c n p := by
  obtain ⟨h1, h2⟩ := RU_add_gap_le_RDI h hc hn hp0 hp1 hz hz1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have : (1 - z) ^ n < p ^ n := pow_lt_pow_left₀ h1 (by linarith) (by omega)
  have := mul_pos (div_pos hc hn0)
    (mul_pos (beta_pos h.zero h.anti (by omega : 1 ≤ n)) (sub_pos.2 this))
  linarith

/-! ## 6. The two levels -/

/-- `z` is a vaccine-induced herd immunity level: `R_U(z) = 1`. -/
def IsVaccineLevel (φ : ℕ → ℝ) (c : ℝ) (n : ℕ) (z : ℝ) : Prop :=
  0 ≤ z ∧ z ≤ 1 ∧ RU φ c n z = 1

/-- `h` is the approximate disease-induced level of the source: an epidemic whose global rate is
multiplied by some `κ` in `(0, 1]` infects the fraction `h > 0`. So a person escapes infection from
outside with probability `p = e^(-κ c h)`, and `h` is the fraction infected for this `p`.
After this epidemic `R_DI = 1`. -/
def IsDiseaseLevel (φ : ℕ → ℝ) (c : ℝ) (n : ℕ) (h : ℝ) : Prop :=
  ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ 0 < h ∧ infected φ n (Real.exp (-(κ * c * h))) = h ∧
    RDI φ c n (Real.exp (-(κ * c * h))) = 1

theorem vaccine_lt_disease (hφ : Admissible φ) {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n)
    {hC hD : ℝ} (hv : IsVaccineLevel φ c n hC) (hd : IsDiseaseLevel φ c n hD) : hC < hD := by
  obtain ⟨κ, hκ, _, hpos, hinf, hR⟩ := hd
  by_contra hle
  have := RU_lt_RDI hφ hc hn (Real.exp_pos (-(κ * c * hD))) (exp_neg_lt (by positivity))
    (hinf.le.trans (not_lt.1 hle)) hv.2.1
  rw [hR, hv.2.2] at this
  exact lt_irrefl _ this

/-! ## 7. The levels exist -/

lemma RU_zero (φ : ℕ → ℝ) (c : ℝ) {n : ℕ} (hn : 0 < n) : RU φ c n 0 = c * mu φ n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [RU, sum_range_succ', sum_eq_zero fun v _ => by simp]
  simp; field_simp

theorem exists_vaccineLevel (φ : ℕ → ℝ) {c : ℝ} {n : ℕ} (hn : 2 ≤ n) (hR : 1 < c * mu φ n) :
    ∃ z, IsVaccineLevel φ c n z := by
  have cont : Continuous (RU φ c n) := by unfold RU; fun_prop
  have h1 : RU φ c n 1 = 0 := by
    rw [RU]
    refine sum_eq_zero fun v _ => ?_
    rcases Nat.eq_zero_or_pos (n - v) with h | h
    · simp [h]
    · simp [h.ne']
  obtain ⟨z, hz, h⟩ := intermediate_value_Icc' (zero_le_one' ℝ) cont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (RU φ c n 1) (RU φ c n 0) by
      rw [h1, RU_zero φ c (by omega)]; exact ⟨zero_le_one, hR.le⟩)
  exact ⟨z, hz.1, hz.2, h⟩

/-- If `R_* = c μ_n > 1`, there is exactly one approximate disease-induced level. -/
theorem existsUnique_diseaseLevel (h : Admissible φ) {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n)
    (hR : 1 < c * mu φ n) : ∃! z, IsDiseaseLevel φ c n z := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set w : ℕ → ℝ := fun k => beta φ k * n.choose k * φ k ^ (n - k) with hw
  have wpos : ∀ k ∈ Icc 1 n, 0 < w k := fun k hk =>
    mul_pos (mul_pos (beta_pos h.zero h.anti (mem_Icc.1 hk).1)
      (by exact_mod_cast Nat.choose_pos (mem_Icc.1 hk).2)) (pow_pos (h.pos k) _)
  set f : ℝ → ℝ := fun t => c / n * ∑ k ∈ Icc 1 n, k * (w k * Real.exp (-t) ^ k) with hf
  have fR : ∀ t, RDI φ c n (Real.exp (-t)) = f t := fun t => by
    rw [RDI_eq h c n (Real.exp_pos _), hf]
    exact congrArg _ (sum_congr rfl fun k _ => by simp only [hw]; ring)
  have ne : (Icc 1 n).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  have kpos : ∀ k ∈ Icc 1 n, (0 : ℝ) < k := fun k hk => by exact_mod_cast (mem_Icc.1 hk).1
  have anti : StrictAnti f := fun s t hst => by
    refine mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty ne fun k hk => ?_) (div_pos hc hn0)
    have := pow_lt_pow_left₀ (Real.exp_lt_exp.2 (neg_lt_neg hst)) (Real.exp_pos _).le
      (by have := (mem_Icc.1 hk).1; omega : k ≠ 0)
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left this (wpos k hk)) (kpos k hk)
  have cont : Continuous f := by simp only [hf]; fun_prop
  have f0 : f 0 = c * mu φ n := by
    have h2 := smu_expand φ (le_refl n)
    rw [to_Icc _ (by simp)] at h2
    have : ∑ k ∈ Icc 1 n, (k : ℝ) * (w k * Real.exp (-0) ^ k) = n * mu φ n := by
      rw [← h2]; exact sum_congr rfl fun k _ => by
        simp only [hw, neg_zero, Real.exp_zero, one_pow]; ring
    simp only [hf]
    rw [this]; field_simp
  have lim : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have e : (0 : ℝ) = c / n * ∑ k ∈ Icc 1 n, k * (w k * 0 ^ k) := by
      rw [sum_eq_zero fun k hk => by
        rw [zero_pow (by have := (mem_Icc.1 hk).1; omega)]; ring]; ring
    rw [e]
    exact (tendsto_finsetSum _ fun k _ => ((Real.tendsto_exp_neg_atTop_nhds_zero.pow k).const_mul
      (w k)).const_mul (k : ℝ)).const_mul _
  obtain ⟨b, hb1, hb0⟩ : ∃ b, f b < 1 ∧ 0 ≤ b :=
    ((lim.eventually_lt_const one_pos).and (Filter.eventually_ge_atTop 0)).exists
  obtain ⟨t, ht, ft⟩ := intermediate_value_Icc' hb0 cont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (f b) (f 0) from ⟨hb1.le, by rw [f0]; exact hR.le⟩)
  have t0 : 0 < t := by
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, f0] at ft; exact absurd ft hR.ne'
    · exact h0
  set z := infected φ n (Real.exp (-t)) with hz
  -- `t ≤ c z(t)`, because `1 - e^(-x) ≥ x e^(-x)`.
  have key : t ≤ c * z := by
    have h1 := mean_S h (by omega : 0 < n) (Real.exp_pos (-t))
    have h2 := mean_n φ n
    have h3 : t * ∑ k ∈ Icc 1 n, k * (w k * Real.exp (-t) ^ k) ≤ z * n := by
      have : z * n = ∑ k ∈ Icc 1 n, w k * (1 - Real.exp (-t) ^ k) := by
        simp only [mul_sub, mul_one, sum_sub_distrib, hw]
        rw [h2, sum_congr rfl fun k _ => by rw [mul_assoc _ (φ k ^ (n - k))], h1]; ring
      rw [this, mul_sum]
      refine sum_le_sum fun k hk => ?_
      have e : Real.exp (-t) ^ k = Real.exp (-(k * t)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have e1 : (k * t + 1) * Real.exp (-(k * t)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (k * t))
          (Real.exp_pos (-(k * t))).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      rw [e]
      have := mul_le_mul_of_nonneg_left (by linarith :
        k * t * Real.exp (-(k * t)) ≤ 1 - Real.exp (-(k * t))) (wpos k hk).le
      linarith
    have h4 : c * ∑ k ∈ Icc 1 n, k * (w k * Real.exp (-t) ^ k) = n := by
      have : f t = 1 := ft
      simp only [hf] at this
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hn0.ne'] at this
      exact this
    have h5 := mul_le_mul_of_nonneg_left h3 hc.le
    have h6 : t * n ≤ c * z * n := by
      calc t * n = c * (t * ∑ k ∈ Icc 1 n, k * (w k * Real.exp (-t) ^ k)) := by rw [← h4]; ring
        _ ≤ _ := h5.trans_eq (by ring)
    exact le_of_mul_le_mul_right h6 hn0
  have z0 : 0 < z := (pos_iff_pos_of_mul_pos (t0.trans_le key)).1 hc
  have cz : t / (c * z) * c * z = t := by field_simp
  refine ⟨z, ⟨t / (c * z), by positivity, (div_le_one (by positivity)).2 key, z0, ?_, ?_⟩, ?_⟩
  · rw [cz]
  · rw [cz, fR]; exact ft
  · rintro y ⟨κ, hκ, _, hy, hinf, hR1⟩
    rw [fR] at hR1
    have : κ * c * y = t := anti.injective (hR1.trans ft.symm)
    rw [this] at hinf
    exact hinf.symm

/-! ## 8. Infectious periods -/

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `φ_k = E e^(-λ_L k T)`. -/
def phi (Pr : Measure Ω) (T : Ω → ℝ) (lamL : ℝ) (k : ℕ) : ℝ :=
  ∫ ω, Real.exp (-(lamL * k * T ω)) ∂Pr

/-- The numbers `φ_k` of every infectious period `T ≥ 0` that is not almost surely `0`. -/
theorem admissible_phi {Pr : Measure Ω} [IsProbabilityMeasure Pr] {T : Ω → ℝ}
    (hT : AEMeasurable T Pr) (h0 : ∀ᵐ ω ∂Pr, 0 ≤ T ω) (h1 : ¬ ∀ᵐ ω ∂Pr, T ω = 0)
    {lamL : ℝ} (hL : 0 < lamL) : Admissible (phi Pr T lamL) := by
  set X : Ω → ℝ := fun ω => Real.exp (-(lamL * T ω)) with hX
  have e : ∀ k, phi Pr T lamL k = ∫ ω, X ω ^ k ∂Pr := fun k => by
    rw [phi]; congr 1; funext ω
    rw [hX, ← Real.exp_nat_mul]; congr 1; ring
  have Xpos : ∀ ω, 0 < X ω := fun ω => Real.exp_pos _
  have Xle : ∀ᵐ ω ∂Pr, X ω ≤ 1 := h0.mono fun ω h => by
    rw [hX, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith)
  have Xm : AEMeasurable X Pr := ((hT.const_mul lamL).neg).exp
  have int : ∀ k : ℕ, Integrable (fun ω => X ω ^ k) Pr := fun k =>
    Integrable.of_bound (Xm.pow_const k).aestronglyMeasurable 1 (Xle.mono fun ω h => by
      rw [Real.norm_of_nonneg (pow_nonneg (Xpos ω).le k)]; exact pow_le_one₀ (Xpos ω).le h)
  have pos : ∀ k, 0 < phi Pr T lamL k := fun k => by
    rw [e]
    refine (integral_pos_iff_support_of_nonneg (fun ω => pow_nonneg (Xpos ω).le k) (int k)).2 ?_
    have : Function.support (fun ω => X ω ^ k) = Set.univ :=
      Set.eq_univ_of_forall fun ω => (pow_pos (Xpos ω) k).ne'
    rw [this]; simp
  refine ⟨by simp [phi], pos, strictAnti_nat_of_succ_lt fun k => ?_, fun j k hj hjk => ?_⟩
  · rw [e, e, ← sub_pos, ← integral_sub (int k) (int (k + 1))]
    have hnn : 0 ≤ᵐ[Pr] fun ω => X ω ^ k - X ω ^ (k + 1) := Xle.mono fun ω h => by
      have := pow_pos (Xpos ω) k
      simp only [Pi.zero_apply, pow_succ]; nlinarith
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun hz => h1 ?_
    have := (integral_eq_zero_iff_of_nonneg_ae hnn ((int k).sub (int (k + 1)))).1 hz.symm
    refine this.mono fun ω h => ?_
    have h2 := pow_pos (Xpos ω) k
    simp only [Pi.zero_apply, pow_succ] at h
    have h3 : X ω = 1 := by
      have : X ω ^ k * (1 - X ω) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h2.ne'
      · linarith
    have h4 : -(lamL * T ω) = 0 := (Real.exp_eq_one_iff _).1 h3
    have h5 : lamL * T ω = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left hL.ne'
  · have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hr : (1 : ℝ) ≤ k / j := (one_le_div hj0).2 (by exact_mod_cast hjk.le)
    have ek : ∀ ω, (X ω ^ j) ^ ((k : ℝ) / j) = X ω ^ k := fun ω => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Xpos ω).le, mul_div_cancel₀ _ hj0.ne',
        Real.rpow_natCast]
    have J := (convexOn_rpow hr).map_integral_le (μ := Pr) (f := fun ω => X ω ^ j)
      (Real.continuous_rpow_const (by positivity)).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun ω => pow_nonneg (Xpos ω).le j) (int j)
      (by simpa only [Function.comp_def, ek] using int k)
    simp only [ek] at J
    rw [← e, ← e] at J
    have J2 := pow_le_pow_left₀ (Real.rpow_nonneg (pos j).le _) J j
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (pos j).le, div_mul_cancel₀ _ hj0.ne',
      Real.rpow_natCast] at J2

/-- **Conjecture 4.12 of Ball, Critcher, Neal and Sirl (2023).** For every household size `n ≥ 2`,
every infectious period `T` (nonnegative, not almost surely `0`), every local rate `λ_L > 0` and
global rate `λ_G > 0`, the approximate disease-induced herd immunity level is larger than the
vaccine-induced one. -/
theorem herd_immunity {Pr : Measure Ω} [IsProbabilityMeasure Pr] {T : Ω → ℝ}
    (hT : AEMeasurable T Pr) (h0 : ∀ᵐ ω ∂Pr, 0 ≤ T ω) (h1 : ¬ ∀ᵐ ω ∂Pr, T ω = 0)
    {lamL lamG : ℝ} (hL : 0 < lamL) (hG : 0 < lamG) {n : ℕ} (hn : 2 ≤ n) {hC hD : ℝ}
    (hv : IsVaccineLevel (phi Pr T lamL) (lamG * ∫ ω, T ω ∂Pr) n hC)
    (hd : IsDiseaseLevel (phi Pr T lamL) (lamG * ∫ ω, T ω ∂Pr) n hD) : hC < hD := by
  have hc : 0 < lamG * ∫ ω, T ω ∂Pr := by
    refine lt_of_le_of_ne (mul_nonneg hG.le (integral_nonneg_of_ae h0)) fun h => ?_
    have := hv.2.2
    rw [← h] at this
    simp [RU] at this
  exact vaccine_lt_disease (admissible_phi hT h0 h1 hL) hc hn hv hd

/-- Both levels exist if `R_* = λ_G E[T] μ_n > 1`, and the second one is unique. -/
theorem levels_exist {Pr : Measure Ω} [IsProbabilityMeasure Pr] {T : Ω → ℝ}
    (hT : AEMeasurable T Pr) (h0 : ∀ᵐ ω ∂Pr, 0 ≤ T ω) (h1 : ¬ ∀ᵐ ω ∂Pr, T ω = 0)
    (hi : Integrable T Pr) {lamL lamG : ℝ} (hL : 0 < lamL) (hG : 0 < lamG) {n : ℕ} (hn : 2 ≤ n)
    (hR : 1 < lamG * (∫ ω, T ω ∂Pr) * mu (phi Pr T lamL) n) :
    (∃ z, IsVaccineLevel (phi Pr T lamL) (lamG * ∫ ω, T ω ∂Pr) n z) ∧
      ∃! z, IsDiseaseLevel (phi Pr T lamL) (lamG * ∫ ω, T ω ∂Pr) n z := by
  have hc : 0 < lamG * ∫ ω, T ω ∂Pr := by
    refine mul_pos hG (lt_of_le_of_ne (integral_nonneg_of_ae h0) fun h => h1 ?_)
    exact (integral_eq_zero_iff_of_nonneg_ae h0 hi).1 h.symm
  exact ⟨exists_vaccineLevel _ hn hR, existsUnique_diseaseLevel (admissible_phi hT h0 h1 hL) hc hn hR⟩

end HouseholdHerdImmunity

#print axioms HouseholdHerdImmunity.beta_eq
#print axioms HouseholdHerdImmunity.P_eq
#print axioms HouseholdHerdImmunity.one_sign_change
#print axioms HouseholdHerdImmunity.beta_pos
#print axioms HouseholdHerdImmunity.RU_add_gap_le_RDI
#print axioms HouseholdHerdImmunity.admissible_phi
#print axioms HouseholdHerdImmunity.herd_immunity
#print axioms HouseholdHerdImmunity.levels_exist
