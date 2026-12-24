import Mathlib

/-!
# Herd immunity in households of equal size

F. Ball, L. Critcher, P. Neal and D. Sirl, *The impact of household structure on disease-induced herd
immunity*, J. Math. Biol. 87 (2023) 83, conjecture: if all households have the same size `n ≥ 2`,
the disease-induced herd immunity level (the approximation of the authors) is larger than the
vaccine-induced level. The names `(2.2)`, `(2.4)`, `(2.5)`, `(3.1)` below are formulas of that paper.
L. Critcher, *Disease-induced herd immunity and household epidemic models*, PhD thesis, Nottingham 2025,
Conjecture 6.2: the level is higher still if contacts outside are replaced by contacts inside the
household during the first epidemic.

This file proves both statements about these formulas, for every `n ≥ 2` and every infectious period.

* `phi`: `φ_k = E e^(-λ_L k T)` for a random variable `T`.
* `beta`, `mu`: `β_k` and the mean outbreak size `μ_n`, as in (2.2). `beta_eq` is the recursion.
* `P`, `infected`: the law of the number of infected persons in a household, the solution of the
  system (2.5), and its mean divided by `n`, as in (2.4). `P_eq` is the system.
* `RU`, `RDI`: the two threshold parameters after vaccination and after the first epidemic.
* `IsVaccineLevel`, `IsDiseaseLevel`: the two herd immunity levels.
* `one_sign_change`: the inequality for sequences, the heart of the first proof.
* `beta_pos`: `β_k > 0` for every strictly decreasing `φ` with `φ_0 = 1`.
* `RU_add_gap_le_RDI`: `R_U < R_DI` with an explicit gap.
* `herd_immunity`: the first conjecture. `levels_exist`: the levels exist if `R_* > 1`.
* `outbreak`, `household`: the epidemic in one household, one infected person after the other.
* `formulas_describe_epidemic`: (2.5) is the law of this epidemic, and (2.2) the mean outbreak size.
* `household_choose`: the formula with the change of measure for the infectious periods.
* `Rnext`: the threshold parameter after a first epidemic with another local rate.
* `RDI_add_gap_le_Rnext`: it is larger than `R_DI` if the local rate was larger, with an explicit gap.
* `IsThesisLevel`: the level of the thesis. `more_infection_inside`: the second conjecture.

**Not in this file:** that (3.1) and `R_DI` are the threshold parameters, the limit of large
populations, and that a level in the sense of `IsThesisLevel` exists.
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

/-! ## 9. The epidemic in one household

One infected person after the other: the person misses each susceptible member with the same probability
`y = e^(-λ T)`, independently given `y`, and `y` is a new random number for each infected person. -/

/-- Mean values of (continuous) functions of a random number in `[0, 1]`. -/
structure IsMean (E : (ℝ → ℝ) → ℝ) : Prop where
  one : E (fun _ => 1) = 1
  lin : ∀ (a b : ℝ) (f g : ℝ → ℝ), Continuous f → Continuous g →
    E (fun x => a * f x + b * g x) = a * E f + b * E g
  mono : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → (∀ x, 0 ≤ x → x ≤ 1 → f x ≤ g x) → E f ≤ E g

/-- The mean of `U h`, if each of `s` persons is missed with probability `y`, and `h` is the number
of the others. -/
def Bern (s : ℕ) (y : ℝ) (U : ℕ → ℝ) : ℝ :=
  ∑ h ∈ range (s + 1), s.choose h * (1 - y) ^ h * y ^ (s - h) * U h

/-- The mean of `F v`, where `v` is the number of persons who are still going to be infected, if there
are `i` infected persons whose contacts are not yet counted, and `s` susceptible persons. -/
def outbreak (E : (ℝ → ℝ) → ℝ) : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, F => F 0
  | i + 1, s, F => E fun y => ∑ h : Fin (s + 1), s.choose h * (1 - y) ^ (h : ℕ) * y ^ (s - h) *
      outbreak E (i + h) (s - h) fun v => F (v + h)
termination_by i s => i + s
decreasing_by have := h.2; omega

/-- The mean of `F v`, where `v` is the number of infected persons in a household of `n` persons who
escape infection from outside independently with probability `p`. -/
def household (E : (ℝ → ℝ) → ℝ) (p : ℝ) (n : ℕ) (F : ℕ → ℝ) : ℝ :=
  Bern n p fun h => outbreak E h (n - h) fun v => F (v + h)

lemma outbreak_zero (E : (ℝ → ℝ) → ℝ) (s : ℕ) (F : ℕ → ℝ) : outbreak E 0 s F = F 0 := by
  rw [outbreak]

lemma outbreak_succ (E : (ℝ → ℝ) → ℝ) (i s : ℕ) (F : ℕ → ℝ) : outbreak E (i + 1) s F =
    E fun y => Bern s y fun h => outbreak E (i + h) (s - h) fun v => F (v + h) := by
  rw [outbreak]
  congr 1; funext y
  exact Fin.sum_univ_eq_sum_range (fun h => (s.choose h : ℝ) * (1 - y) ^ h * y ^ (s - h) *
    outbreak E (i + h) (s - h) fun v => F (v + h)) (s + 1)

lemma Bern_cont (s : ℕ) (U : ℕ → ℝ) : Continuous fun y => Bern s y U := by
  unfold Bern; fun_prop

lemma Bern_congr {s : ℕ} {y : ℝ} {U V : ℕ → ℝ} (h : ∀ k ≤ s, U k = V k) :
    Bern s y U = Bern s y V :=
  sum_congr rfl fun k hk => by rw [h k (by have := mem_range.1 hk; omega)]

lemma Bern_mono {s : ℕ} {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {U V : ℕ → ℝ} (h : ∀ k ≤ s, U k ≤ V k) :
    Bern s y U ≤ Bern s y V :=
  sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h k (by have := mem_range.1 hk; omega))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.2 h1) _)) (pow_nonneg h0 _))

lemma Bern_lin (s : ℕ) (y a b : ℝ) (U V : ℕ → ℝ) :
    Bern s y (fun k => a * U k + b * V k) = a * Bern s y U + b * Bern s y V := by
  simp only [Bern, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

lemma Bern_one (s : ℕ) (y : ℝ) : Bern s y (fun _ => 1) = 1 := by
  have := add_pow (1 - y) y s
  rw [sub_add_cancel, one_pow] at this
  exact (sum_congr rfl fun k _ => by ring).trans this.symm

lemma Bern_succ (s : ℕ) (y : ℝ) (U : ℕ → ℝ) :
    Bern (s + 1) y U = y * Bern s y U + (1 - y) * Bern s y fun k => U (k + 1) := by
  have e : ∀ k ∈ range (s + 1), ((s + 1).choose (k + 1) : ℝ) * (1 - y) ^ (k + 1) *
      y ^ (s + 1 - (k + 1)) * U (k + 1) = s.choose (k + 1) * (1 - y) ^ (k + 1) * y ^ (s - k) * U (k + 1)
      + (1 - y) * (s.choose k * (1 - y) ^ k * y ^ (s - k) * U (k + 1)) := fun k _ => by
    rw [Nat.choose_succ_succ, show s + 1 - (k + 1) = s - k by omega]; push_cast; ring
  rw [Bern, sum_range_succ', sum_congr rfl e, sum_add_distrib, ← mul_sum]
  have e2 : y * Bern s y U = ∑ k ∈ range (s + 1), (s.choose (k + 1) : ℝ) * (1 - y) ^ (k + 1) *
      y ^ (s - k) * U (k + 1) + y ^ (s + 1) * U 0 := by
    rw [Bern, sum_range_succ', sum_range_succ (fun k => (s.choose (k + 1) : ℝ) * (1 - y) ^ (k + 1) *
      y ^ (s - k) * U (k + 1)), Nat.choose_succ_self, mul_add, mul_sum]
    have : ∀ k ∈ range s, y * ((s.choose (k + 1) : ℝ) * (1 - y) ^ (k + 1) * y ^ (s - (k + 1)) *
        U (k + 1)) = s.choose (k + 1) * (1 - y) ^ (k + 1) * y ^ (s - k) * U (k + 1) := fun k hk => by
      rw [show s - k = s - (k + 1) + 1 by have := mem_range.1 hk; omega]; ring
    rw [sum_congr rfl this]
    simp; ring
  rw [e2]
  simp only [Bern, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero]
  ring

/-- If `U` decreases, the mean increases with the probability to be missed. -/
lemma Bern_anti {y y' : ℝ} (h0 : 0 ≤ y) (hy : y ≤ y') (h1 : y' ≤ 1) (s : ℕ) : ∀ U : ℕ → ℝ,
    (∀ k < s, U (k + 1) ≤ U k) → Bern s y U ≤ Bern s y' U := by
  induction s with
  | zero => intro U _; simp [Bern]
  | succ s ih =>
    intro U hU
    rw [Bern_succ, Bern_succ]
    have a := ih U fun k hk => hU k (by omega)
    have b := ih (fun k => U (k + 1)) fun k hk => hU (k + 1) (by omega)
    have c : Bern s y (fun k => U (k + 1)) ≤ Bern s y U :=
      Bern_mono h0 (hy.trans h1) fun k hk => hU k (by omega)
    have a' := mul_le_mul_of_nonneg_left a (h0.trans hy)
    have b' := mul_le_mul_of_nonneg_left b (sub_nonneg.2 h1)
    have c' := mul_le_mul_of_nonneg_left c (sub_nonneg.2 hy)
    linarith

/-- `C(s,h) C(s-h,k) = C(s,k) C(s-k,h)` in the form that is needed. -/
lemma Bern_choose {s k : ℕ} (hk : k ≤ s) (y : ℝ) (V : ℕ → ℝ) :
    Bern s y (fun h => (s - h).choose k * V h) = s.choose k * (y ^ k * Bern (s - k) y V) := by
  rw [Bern, Bern, mul_sum, mul_sum]
  symm
  refine (sum_congr rfl fun h hh => ?_).trans
    (sum_subset (range_mono (by omega : s - k + 1 ≤ s + 1)) ?_)
  · have hh := mem_range.1 hh
    have c : (s.choose h : ℝ) * (s - h).choose k = s.choose k * (s - k).choose h := by
      have h1 := Nat.choose_mul (n := s) (k := h + k) (s := h) (by omega)
      have h2 := Nat.choose_mul (n := s) (k := h + k) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left] at h1
      rw [Nat.add_sub_cancel] at h2
      rw [Nat.choose_symm_add] at h1
      exact_mod_cast h1.symm.trans h2
    have e : y ^ (s - h) = y ^ k * y ^ (s - k - h) := by rw [← pow_add]; congr 1; omega
    rw [e]
    linear_combination (-((1 - y) ^ h * (y ^ k * y ^ (s - k - h)) * V h)) * c
  · intro h hh' hh
    have hh' := mem_range.1 hh'
    have hh : s - k + 1 ≤ h := by simpa using hh
    rw [Nat.choose_eq_zero_of_lt (by omega : s - h < k)]; simp

variable {E : (ℝ → ℝ) → ℝ}

lemma IsMean.const_mul (hE : IsMean E) (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    E (fun x => a * f x) = a * E f := by
  have := hE.lin a 0 f f hf hf
  simpa using this

/-! ### Simple properties: only `F 0, …, F s` matter, and the mean is linear and monotone in `F`. -/

lemma outbreak_congr (E : (ℝ → ℝ) → ℝ) (N : ℕ) : ∀ i s, i + s = N → ∀ F G : ℕ → ℝ, (∀ v ≤ s, F v = G v) →
    outbreak E i s F = outbreak E i s G := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro i s hN F G h
    cases i with
    | zero => rw [outbreak_zero, outbreak_zero, h 0 (Nat.zero_le _)]
    | succ i =>
      rw [outbreak_succ, outbreak_succ]
      congr 1; funext y
      exact Bern_congr fun k hk => ih (i + s) (by omega) (i + k) (s - k) (by omega) _ _ fun v hv =>
        h _ (by omega)

lemma outbreak_lin (hE : IsMean E) (a b : ℝ) (N : ℕ) : ∀ i s, i + s = N → ∀ F G : ℕ → ℝ,
    outbreak E i s (fun v => a * F v + b * G v) = a * outbreak E i s F + b * outbreak E i s G := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro i s hN F G
    cases i with
    | zero => simp only [outbreak_zero]
    | succ i =>
      simp only [outbreak_succ]
      rw [← hE.lin _ _ _ _ (Bern_cont _ _) (Bern_cont _ _)]
      congr 1; funext y
      rw [← Bern_lin]
      exact Bern_congr fun k hk => ih (i + s) (by omega) _ _ (by omega) _ _

lemma outbreak_smul (hE : IsMean E) (a : ℝ) (i s : ℕ) (F : ℕ → ℝ) :
    outbreak E i s (fun v => a * F v) = a * outbreak E i s F := by
  have := outbreak_lin hE a 0 _ i s rfl F F
  simpa using this

lemma outbreak_one (hE : IsMean E) (N : ℕ) : ∀ i s, i + s = N → outbreak E i s (fun _ => 1) = 1 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro i s hN
    cases i with
    | zero => rw [outbreak_zero]
    | succ i =>
      rw [outbreak_succ]
      refine Eq.trans ?_ hE.one
      congr 1; funext y
      exact (Bern_congr fun k hk => ih (i + s) (by omega) (i + k) (s - k) (by omega)).trans
        (Bern_one s y)

lemma outbreak_mono (hE : IsMean E) (N : ℕ) : ∀ i s, i + s = N → ∀ F G : ℕ → ℝ, (∀ v ≤ s, F v ≤ G v) →
    outbreak E i s F ≤ outbreak E i s G := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro i s hN F G h
    cases i with
    | zero => rw [outbreak_zero, outbreak_zero]; exact h 0 (Nat.zero_le _)
    | succ i =>
      rw [outbreak_succ, outbreak_succ]
      refine hE.mono _ _ (Bern_cont _ _) (Bern_cont _ _) fun y h0 h1 => ?_
      exact Bern_mono h0 h1 fun k hk =>
        ih (i + s) (by omega) _ _ (by omega) _ _ fun v hv => h _ (by omega)

lemma outbreak_le (hE : IsMean E) (i s : ℕ) {F : ℕ → ℝ} (hF : Antitone F) :
    outbreak E i s F ≤ F 0 := by
  have a := outbreak_mono hE _ i s rfl F (fun v => F 0 * (fun _ => 1) v + 0 * (fun _ => 1) v)
    fun v _ => by simpa using hF (Nat.zero_le v)
  rw [outbreak_lin hE _ _ _ i s rfl, outbreak_one hE _ i s rfl] at a
  simpa using a

/-- One more susceptible person, or one more infected person instead of a susceptible one: more
infections. (`F` decreases, so the mean of `F` becomes smaller.) -/
lemma outbreak_step (hE : IsMean E) (N : ℕ) : ∀ i s, i + s = N → ∀ F : ℕ → ℝ, Antitone F →
    outbreak E i (s + 1) F ≤ outbreak E i s F ∧
      outbreak E (i + 1) s (fun v => F (v + 1)) ≤ outbreak E i (s + 1) F := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro i s hN F hF
    have shift : ∀ k, Antitone fun v => F (v + k) := fun k a b h => hF (by omega)
    cases i with
    | zero =>
      rw [outbreak_zero, outbreak_zero]
      exact ⟨le_rfl, (outbreak_le hE _ _ (shift 1)).trans (hF (by omega))⟩
    | succ i =>
      have st : ∀ k ≤ s, outbreak E (i + k) (s + 1 - k) (fun v => F (v + k)) ≤
            outbreak E (i + k) (s - k) (fun v => F (v + k)) ∧
          outbreak E (i + (k + 1)) (s - k) (fun v => F (v + (k + 1))) ≤
            outbreak E (i + k) (s + 1 - k) (fun v => F (v + k)) := fun k hk => by
        have := ih (i + s) (by omega) (i + k) (s - k) (by omega) _ (shift k)
        rw [show s - k + 1 = s + 1 - k by omega] at this
        refine ⟨this.1, le_trans (le_of_eq ?_) this.2⟩
        rw [show i + (k + 1) = i + k + 1 by omega]
        congr 1; funext v; congr 1; omega
      constructor
      · rw [outbreak_succ, outbreak_succ]
        refine hE.mono _ _ (Bern_cont _ _) (Bern_cont _ _) fun y h0 h1 => ?_
        rw [Bern_succ]
        have a : Bern s y (fun k => outbreak E (i + k) (s + 1 - k) fun v => F (v + k)) ≤
            Bern s y fun k => outbreak E (i + k) (s - k) fun v => F (v + k) :=
          Bern_mono h0 h1 fun k hk => (st k hk).1
        have b : Bern s y (fun k => outbreak E (i + (k + 1)) (s + 1 - (k + 1))
            fun v => F (v + (k + 1))) ≤
            Bern s y fun k => outbreak E (i + k) (s - k) fun v => F (v + k) :=
          Bern_mono h0 h1 fun k hk => by
            rw [show s + 1 - (k + 1) = s - k by omega]; exact (st k hk).2.trans (st k hk).1
        have a' := mul_le_mul_of_nonneg_left a h0
        have b' := mul_le_mul_of_nonneg_left b (sub_nonneg.2 h1)
        linarith
      · rw [outbreak_succ, outbreak_succ]
        refine hE.mono _ _ (Bern_cont _ _) (Bern_cont _ _) fun y h0 h1 => ?_
        rw [Bern_succ]
        have e : Bern s y (fun k => outbreak E (i + 1 + k) (s - k) fun v => F (v + k + 1)) =
            Bern s y fun k => outbreak E (i + (k + 1)) (s - k) fun v => F (v + (k + 1)) :=
          Bern_congr fun k _ => by rw [show i + 1 + k = i + (k + 1) by omega]; rfl
        rw [e]
        have a : Bern s y (fun k => outbreak E (i + (k + 1)) (s - k) fun v => F (v + (k + 1))) ≤
            Bern s y fun k => outbreak E (i + k) (s + 1 - k) fun v => F (v + k) :=
          Bern_mono h0 h1 fun k hk => (st k hk).2
        have b : Bern s y (fun k => outbreak E (i + (k + 1)) (s - k) fun v => F (v + (k + 1))) =
            Bern s y fun k => outbreak E (i + (k + 1)) (s + 1 - (k + 1)) fun v => F (v + (k + 1)) :=
          Bern_congr fun k _ => by rw [show s + 1 - (k + 1) = s - k by omega]
        have a' := mul_le_mul_of_nonneg_left a h0
        rw [← b]
        linarith

lemma household_anti (hE : IsMean E) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {F : ℕ → ℝ} (hF : Antitone F)
    {m n : ℕ} (hmn : m ≤ n) : household E p n F ≤ household E p m F := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine le_trans ?_ ih
    have shift : ∀ k, Antitone fun v => F (v + k) := fun k a b h => hF (by omega)
    have st : ∀ k ≤ n, outbreak E k (n + 1 - k) (fun v => F (v + k)) ≤
          outbreak E k (n - k) (fun v => F (v + k)) ∧
        outbreak E (k + 1) (n - k) (fun v => F (v + (k + 1))) ≤
          outbreak E k (n + 1 - k) (fun v => F (v + k)) := fun k hk => by
      have := outbreak_step hE _ k (n - k) rfl _ (shift k)
      rw [show n - k + 1 = n + 1 - k by omega] at this
      refine ⟨this.1, le_trans (le_of_eq ?_) this.2⟩
      congr 1; funext v; congr 1; omega
    rw [household, household, Bern_succ]
    have a : Bern n p (fun k => outbreak E k (n + 1 - k) fun v => F (v + k)) ≤
        Bern n p fun k => outbreak E k (n - k) fun v => F (v + k) :=
      Bern_mono h0 h1 fun k hk => (st k hk).1
    have b : Bern n p (fun k => outbreak E (k + 1) (n + 1 - (k + 1)) fun v => F (v + (k + 1))) ≤
        Bern n p fun k => outbreak E k (n - k) fun v => F (v + k) :=
      Bern_mono h0 h1 fun k hk => by
        rw [show n + 1 - (k + 1) = n - k by omega]; exact (st k hk).2.trans (st k hk).1
    have a' := mul_le_mul_of_nonneg_left a h0
    have b' := mul_le_mul_of_nonneg_left b (sub_nonneg.2 h1)
    linarith

lemma household_congr (E : (ℝ → ℝ) → ℝ) (p : ℝ) {n : ℕ} {F G : ℕ → ℝ} (h : ∀ v ≤ n, F v = G v) :
    household E p n F = household E p n G :=
  Bern_congr fun k _ => outbreak_congr E _ _ _ rfl _ _ fun _ _ => h _ (by omega)

lemma household_lin (hE : IsMean E) (p : ℝ) (n : ℕ) (a b : ℝ) (F G : ℕ → ℝ) :
    household E p n (fun v => a * F v + b * G v) = a * household E p n F + b * household E p n G := by
  rw [household, household, household, ← Bern_lin]
  exact Bern_congr fun k _ => outbreak_lin hE _ _ _ _ _ rfl _ _

lemma household_one (hE : IsMean E) (p : ℝ) (n : ℕ) : household E p n (fun _ => 1) = 1 := by
  exact (Bern_congr fun k _ => outbreak_one hE _ k (n - k) rfl).trans (Bern_one n p)

lemma household_mono (hE : IsMean E) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n : ℕ} {F G : ℕ → ℝ}
    (h : ∀ v ≤ n, F v ≤ G v) : household E p n F ≤ household E p n G :=
  Bern_mono h0 h1 fun k _ => outbreak_mono hE _ _ _ rfl _ _ fun _ _ => h _ (by omega)

/-! ### The change of measure -/

/-- The mean for the law with the density `y^k / E y^k`. -/
def tilt (E : (ℝ → ℝ) → ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ := E (fun y => y ^ k * f y) / E fun y => y ^ k

lemma tilt_isMean (hE : IsMean E) {k : ℕ} (hk : 0 < E fun y => y ^ k) : IsMean (tilt E k) where
  one := by simp only [tilt, mul_one]; exact div_self hk.ne'
  lin a b f g hf hg := by
    have := hE.lin a b (fun y => y ^ k * f y) (fun y => y ^ k * g y) (by fun_prop) (by fun_prop)
    simp only [tilt]
    rw [show (fun x => x ^ k * (a * f x + b * g x)) =
      fun x => a * (x ^ k * f x) + b * (x ^ k * g x) by funext x; ring, this]
    ring
  mono f g hf hg h := div_le_div_of_nonneg_right
    (hE.mono _ _ (by fun_prop) (by fun_prop) fun x h0 h1 =>
      mul_le_mul_of_nonneg_left (h x h0 h1) (pow_nonneg h0 k)) hk.le

/-- Larger `k` gives more weight to large `y`, that is, to short infectious periods. -/
lemma tilt_mono (hE : IsMean E) (hpos : ∀ k, 0 < E fun y => y ^ k) {j k : ℕ} (hjk : j ≤ k)
    {g : ℝ → ℝ} (hg : Continuous g) (hm : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → g x ≤ g y) :
    tilt E j g ≤ tilt E k g := by
  rcases hjk.eq_or_lt with rfl | hjk
  · exact le_rfl
  obtain ⟨d, hd, rfl⟩ : ∃ d, d ≠ 0 ∧ k = j + d := ⟨k - j, by omega, by omega⟩
  set r := (E fun y => y ^ (j + d)) / E fun y => y ^ j with hr
  have r0 : 0 ≤ r := (div_pos (hpos _) (hpos _)).le
  have r1 : r ≤ 1 := (div_le_one (hpos j)).2 (hE.mono _ _ (by fun_prop) (by fun_prop)
    fun x h0 h1 => pow_le_pow_of_le_one h0 h1 (by omega))
  set a := r ^ ((d : ℝ)⁻¹) with ha
  have a0 : 0 ≤ a := Real.rpow_nonneg r0 _
  have ad : a ^ d = r := Real.rpow_inv_natCast_pow r0 hd
  have a1 : a ≤ 1 := Real.rpow_le_one r0 r1 (by positivity)
  have key : E (fun y => 0 * y + 0 * y) ≤ E fun y => 1 * (y ^ (j + d) * g y) + (-1) *
      (r * (y ^ j * g y) + g a * (y ^ (j + d) - r * y ^ j)) := by
    refine hE.mono _ _ (by fun_prop) (by fun_prop) fun y h0 h1 => ?_
    have : 0 ≤ y ^ j * ((y ^ d - a ^ d) * (g y - g a)) := by
      refine mul_nonneg (pow_nonneg h0 j) ?_
      rcases le_total y a with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ h0 h d))
          (sub_nonpos.2 (hm _ _ h0 h a1))
      · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ a0 h d)) (sub_nonneg.2 (hm _ _ a0 h h1))
    rw [ad] at this
    rw [pow_add]; linarith
  rw [hE.lin _ _ _ _ (by fun_prop) (by fun_prop), hE.lin _ _ _ _ (by fun_prop) (by fun_prop),
    hE.lin _ _ _ _ (by fun_prop) (by fun_prop)] at key
  have e : E (fun y => y ^ (j + d) - r * y ^ j) = 0 := by
    have := hE.lin 1 (-r) (fun y => y ^ (j + d)) (fun y => y ^ j) (by fun_prop) (by fun_prop)
    rw [show (fun y : ℝ => y ^ (j + d) - r * y ^ j) =
      fun y => 1 * y ^ (j + d) + -r * y ^ j by funext y; ring, this, hr]
    have := (hpos j).ne'
    field_simp; ring
  rw [e] at key
  rw [tilt, tilt, div_le_div_iff₀ (hpos _) (hpos _)]
  have k2 : r * E (fun y => y ^ j * g y) ≤ E fun y => y ^ (j + d) * g y := by linarith
  rw [hr, div_mul_eq_mul_div, div_le_iff₀ (hpos j)] at k2
  linarith

lemma outbreak_tilt (hE : IsMean E) (hpos : ∀ k, 0 < E fun y => y ^ k) {j k : ℕ} (hjk : j ≤ k)
    (N : ℕ) : ∀ i s, i + s = N → ∀ F : ℕ → ℝ, Antitone F →
      outbreak (tilt E j) i s F ≤ outbreak (tilt E k) i s F := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro i s hN F hF
    have shift : ∀ k, Antitone fun v => F (v + k) := fun k a b h => hF (by omega)
    cases i with
    | zero => rw [outbreak_zero, outbreak_zero]
    | succ i =>
      rw [outbreak_succ, outbreak_succ]
      refine (tilt_mono hE hpos hjk (Bern_cont _ _) fun x y h0 hxy h1 =>
        Bern_anti h0 hxy h1 s _ fun h hh => ?_).trans
        ((tilt_isMean hE (hpos k)).mono _ _ (Bern_cont _ _) (Bern_cont _ _) fun y h0 h1 =>
          Bern_mono h0 h1 fun h hh => ih (i + s) (by omega) _ _ (by omega) _ (shift h))
      have := (outbreak_step (tilt_isMean hE (hpos j)) _ (i + h) (s - (h + 1)) rfl _ (shift h)).2
      rw [show s - (h + 1) + 1 = s - h by omega] at this
      refine le_trans (le_of_eq ?_) this
      rw [show i + (h + 1) = i + h + 1 by omega]
      congr 1; funext v; congr 1; omega

lemma household_tilt (hE : IsMean E) (hpos : ∀ k, 0 < E fun y => y ^ k) {j k : ℕ} (hjk : j ≤ k)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) {F : ℕ → ℝ} (hF : Antitone F) :
    household (tilt E j) p n F ≤ household (tilt E k) p n F :=
  Bern_mono h0 h1 fun h _ => outbreak_tilt hE hpos hjk _ _ _ rfl _ fun a b hab => hF (by omega)

/-- The formula with the change of measure, for an outbreak. -/
lemma outbreak_choose (hE : IsMean E) {k : ℕ} (hk : 0 < E fun y => y ^ k) (z : ℝ) (N : ℕ) :
    ∀ i s, i + s = N → k ≤ s →
    outbreak E i s (fun v => (s - v).choose k * z ^ (s - v - k)) = s.choose k *
      ((E fun y => y ^ k) ^ i * outbreak (tilt E k) i (s - k)
        fun v => (E fun y => y ^ k) ^ v * z ^ (s - k - v)) := by
  set m := E fun y => y ^ k with hm
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro i s hN hs
    cases i with
    | zero => simp [outbreak_zero]
    | succ i =>
      have hT := tilt_isMean hE hk
      rw [outbreak_succ, outbreak_succ]
      have e : ∀ y : ℝ, Bern s y (fun h => outbreak E (i + h) (s - h)
          fun v => ((s - (v + h)).choose k : ℝ) * z ^ (s - (v + h) - k)) =
          (s.choose k * m ^ i) * (y ^ k * Bern (s - k) y fun h => outbreak (tilt E k) (i + h) (s - k - h)
            fun v => m ^ (v + h) * z ^ (s - k - (v + h))) := fun y => by
        have e1 : Bern s y (fun h => outbreak E (i + h) (s - h)
            fun v => ((s - (v + h)).choose k : ℝ) * z ^ (s - (v + h) - k)) =
            Bern s y fun h => (s - h).choose k * (m ^ i * outbreak (tilt E k) (i + h) (s - k - h)
              fun v => m ^ (v + h) * z ^ (s - k - (v + h))) := by
          refine Bern_congr fun h hh => ?_
          have e2 : (fun v => ((s - (v + h)).choose k : ℝ) * z ^ (s - (v + h) - k)) =
              fun v => ((s - h - v).choose k : ℝ) * z ^ (s - h - v - k) := by
            funext v; rw [show s - (v + h) = s - h - v by omega]
          rw [e2]
          rcases le_or_gt k (s - h) with hk' | hk'
          · rw [ih (i + s) (by omega) (i + h) (s - h) (by omega) hk']
            rw [show s - h - k = s - k - h by omega, pow_add, mul_assoc (m ^ i),
              ← outbreak_smul hT]
            congr 3; funext v
            rw [show s - k - (v + h) = s - k - h - v by omega]; ring
          · rw [Nat.choose_eq_zero_of_lt hk', outbreak_congr E _ _ _ rfl _ (fun _ => 0 * 1 + 0 * 1)
              fun v hv => by rw [Nat.choose_eq_zero_of_lt (by omega)]; ring,
              outbreak_lin hE 0 0 _ _ _ rfl (fun _ => 1) fun _ => 1]
            simp
        have e4 := Bern_lin (s - k) y (m ^ i) 0 (fun h => outbreak (tilt E k) (i + h) (s - k - h)
              fun v => m ^ (v + h) * z ^ (s - k - (v + h))) fun _ => 0
        simp only [zero_mul, add_zero] at e4
        rw [e1, Bern_choose hs, e4]; ring
      simp only [e]
      rw [hE.const_mul (s.choose k * m ^ i) (f := fun y => y ^ k * Bern (s - k) y fun h =>
        outbreak (tilt E k) (i + h) (s - k - h) fun v => m ^ (v + h) * z ^ (s - k - (v + h)))
        ((continuous_pow k).mul (Bern_cont _ _)), tilt, ← hm]
      have := hk.ne'
      field_simp
      ring

/-- The formula with the change of measure, for a household:
`E C(S,k) z^(S-k) = C(n,k) p^k E^(k)[m_k^v z^(n-k-v)]`, where `S` is the number of survivors, `m_k = E y^k`,
and `v` is the number of infected persons among `n - k` persons under the changed law. -/
theorem household_choose (hE : IsMean E) {k : ℕ} (hk : 0 < E fun y => y ^ k) (z p : ℝ) {n : ℕ}
    (hn : k ≤ n) : household E p n (fun v => (n - v).choose k * z ^ (n - v - k)) =
      n.choose k * (p ^ k * household (tilt E k) p (n - k)
        fun v => (E fun y => y ^ k) ^ v * z ^ (n - k - v)) := by
  set m := E fun y => y ^ k with hm
  have hT := tilt_isMean hE hk
  rw [household, household, ← Bern_choose hn]
  refine Bern_congr fun h hh => ?_
  have e2 : (fun v => ((n - (v + h)).choose k : ℝ) * z ^ (n - (v + h) - k)) =
      fun v => ((n - h - v).choose k : ℝ) * z ^ (n - h - v - k) := by
    funext v; rw [show n - (v + h) = n - h - v by omega]
  rw [e2]
  rcases le_or_gt k (n - h) with hk' | hk'
  · rw [outbreak_choose hE hk z _ h (n - h) rfl hk']
    rw [show n - h - k = n - k - h by omega, ← hm, ← outbreak_smul hT]
    congr 2; funext v
    rw [show n - k - (v + h) = n - k - h - v by omega]; ring
  · rw [Nat.choose_eq_zero_of_lt hk', outbreak_congr E _ _ _ rfl _ (fun _ => 0 * 1 + 0 * 1)
      fun v hv => by rw [Nat.choose_eq_zero_of_lt (by omega)]; ring,
      outbreak_lin hE 0 0 _ _ _ rfl (fun _ => 1) fun _ => 1]
    simp

lemma household_smul (hE : IsMean E) (p : ℝ) (n : ℕ) (a : ℝ) (F : ℕ → ℝ) :
    household E p n (fun v => a * F v) = a * household E p n F := by
  have := household_lin hE p n a 0 F F
  simpa using this

/-! ### The formulas (2.5) and (2.2) of the source describe this epidemic -/

/-- **The system (2.5) gives the law of the epidemic.** For `F v = 1` if `v = u` and `0` otherwise, the
right side is the probability that `u` persons are infected. -/
theorem P_is_law (hE : IsMean E) (hpos : ∀ k, 0 < E fun y => y ^ k) {p : ℝ} (hp : 0 < p) (n : ℕ)
    (F : ℕ → ℝ) : ∑ v ∈ range (n + 1), P (fun k => E fun y => y ^ k) p n v * F v =
      household E p n F := by
  set φ : ℕ → ℝ := fun k => E fun y => y ^ k with hφ
  -- both sides agree for the functions `C(n-v,k) φ_k^(n-v-k)`
  have base : ∀ k ≤ n, ∑ v ∈ range (n + 1), P φ p n v * ((n - v).choose k * φ k ^ (n - v - k)) =
      household E p n fun v => (n - v).choose k * φ k ^ (n - v - k) := fun k hk => by
    rw [mean_P hpos hp hk, household_choose hE (hpos k) _ _ hk]
    have : household (tilt E k) p (n - k) (fun v => (E fun y => y ^ k) ^ v * φ k ^ (n - k - v)) =
        φ k ^ (n - k) := by
      rw [household_congr (G := fun v => φ k ^ (n - k) * (fun _ => 1) v), household_smul
        (tilt_isMean hE (hpos k)), household_one (tilt_isMean hE (hpos k)), mul_one]
      intro v hv
      rw [mul_one, ← pow_add]; congr 1; omega
    rw [this]; ring
  -- these functions span all functions on `0, …, n`
  suffices H : ∀ m ≤ n + 1, ∀ F : ℕ → ℝ, (∀ v ≤ n, m ≤ v → F v = 0) →
      ∑ v ∈ range (n + 1), P φ p n v * F v = household E p n F from
    H (n + 1) le_rfl F fun v h1 h2 => by omega
  intro m
  induction m with
  | zero =>
    intro _ F h
    rw [household_congr E p (G := fun v => 0 * (fun _ => 1) v) fun v hv => by
      rw [h v hv (Nat.zero_le v)]; ring, household_smul hE, zero_mul]
    exact sum_eq_zero fun v hv => by
      rw [h v (by have := mem_range.1 hv; omega) (Nat.zero_le v), mul_zero]
  | succ m ih =>
    intro hm F h
    have hk : n - m ≤ n := Nat.sub_le n m
    set e : ℕ → ℝ := fun v => (n - v).choose (n - m) * φ (n - m) ^ (n - v - (n - m)) with he
    have h1 := ih (by omega) (fun v => 1 * F v + -F m * e v) fun v hv hmv => by
      rcases hmv.eq_or_lt with rfl | hmv
      · simp [he]
      · rw [h v hv hmv, he]
        simp only
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [household_lin hE] at h1
    have h2 := base (n - m) hk
    have h3 : ∑ v ∈ range (n + 1), P φ p n v * (1 * F v + -F m * e v) =
        ∑ v ∈ range (n + 1), P φ p n v * F v + -F m * ∑ v ∈ range (n + 1), P φ p n v * e v := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
    rw [h3, h2] at h1
    linarith

/-- **Formula (2.2) gives the mean size of an outbreak** that one infected person starts among `n`
persons, including this person. -/
theorem mu_is_mean (hE : IsMean E) (hpos : ∀ k, 0 < E fun y => y ^ k) (n : ℕ) :
    mu (fun k => E fun y => y ^ k) (n + 1) = outbreak E 1 n fun v => (v : ℝ) + 1 := by
  set φ : ℕ → ℝ := fun k => E fun y => y ^ k with hφ
  have base : ∀ k ≤ n, outbreak E 1 n (fun v => (n - v).choose k * φ k ^ (n - v - k)) =
      n.choose k * φ k ^ (n + 1 - k) := fun k hk => by
    have hT := tilt_isMean hE (hpos k)
    rw [outbreak_choose hE (hpos k) _ _ 1 n rfl hk, outbreak_congr _ _ 1 (n - k) rfl _
      (fun v => φ k ^ (n - k) * (fun _ => 1) v), outbreak_smul hT, outbreak_one hT _ _ _ rfl,
      show n + 1 - k = n - k + 1 by omega]
    · ring
    · intro v hv
      rw [mul_one, ← pow_add]; congr 1; omega
  have lin : ∀ m, outbreak E 1 n (fun v => ∑ k ∈ range m, beta φ k * ((n - v).choose k *
      φ k ^ (n - v - k))) = ∑ k ∈ range m, beta φ k * outbreak E 1 n fun v => (n - v).choose k *
        φ k ^ (n - v - k) := fun m => by
    induction m with
    | zero =>
      have := outbreak_smul hE 0 1 n fun _ => 1
      simpa using this
    | succ m ih =>
      rw [sum_range_succ, ← ih, ← one_mul (outbreak E 1 n fun v => ∑ k ∈ range m, _),
        ← outbreak_lin hE _ _ _ _ _ rfl]
      congr 1; funext v; rw [sum_range_succ]; ring
  have h1 : outbreak E 1 n (fun v => ((n - v : ℕ) : ℝ)) =
      ∑ k ∈ range (n + 1), n.choose k * beta φ k * φ k ^ (n + 1 - k) := by
    have : (fun v => ((n - v : ℕ) : ℝ)) = fun v => ∑ k ∈ range (n + 1), beta φ k *
        ((n - v).choose k * φ k ^ (n - v - k)) := by
      funext v; rw [s_expand φ (Nat.sub_le n v)]
    rw [this, lin]
    exact sum_congr rfl fun k hk => by rw [base k (by have := mem_range.1 hk; omega)]; ring
  have h2 : outbreak E 1 n (fun v => (v : ℝ) + 1) = outbreak E 1 n fun v => ((n + 1 : ℕ) : ℝ) *
      (fun _ => 1) v + -1 * (fun v => ((n - v : ℕ) : ℝ)) v :=
    outbreak_congr E _ 1 n rfl _ _ fun v hv => by push_cast [hv]; ring
  rw [h2, outbreak_lin hE _ _ _ _ _ rfl, outbreak_one hE _ _ _ rfl, mu, Nat.add_sub_cancel, ← h1]
  ring

/-! ## 10. More infection inside the household -/

/-- If the sign of `d` changes at most once, from `-` to `+`. -/
lemma one_sign {n : ℕ} (hn : 1 ≤ n) {w d : ℕ → ℝ} (hw : ∀ k ∈ Icc 1 n, 0 < w k) (dn : 0 < d n)
    (step : ∀ j ∈ Icc 1 n, ∀ k ∈ Icc 1 n, j < k → 0 ≤ d j → 0 ≤ d k)
    (hs : 0 ≤ ∑ k ∈ Icc 1 n, w k * d k) : w n * d n ≤ ∑ k ∈ Icc 1 n, k * (w k * d k) := by
  have hnn : n ∈ Icc 1 n := mem_Icc.2 ⟨hn, le_rfl⟩
  have ex : ∃ k, k ∈ Icc 1 n ∧ 0 ≤ d k := ⟨n, hnn, dn.le⟩
  classical
  set m := Nat.find ex with hm
  obtain ⟨hmI, hmd⟩ : m ∈ Icc 1 n ∧ 0 ≤ d m := Nat.find_spec ex
  have below : ∀ k ∈ Icc 1 n, k < m → d k < 0 := fun k hk hkm => by
    by_contra h; exact Nat.find_min ex hkm ⟨hk, not_lt.1 h⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hmI).1
  have mn : (m : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hmI).2
  have zero := mul_nonneg (sub_nonneg.2 m1) hs
  have nonneg : ∀ k ∈ Icc 1 n, 0 ≤ ((k : ℝ) - (m - 1)) * (w k * d k) := fun k hk => by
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
  have key := single_le_sum nonneg hnn
  have split : ∑ k ∈ Icc 1 n, ((k : ℝ) - (m - 1)) * (w k * d k) =
      ∑ k ∈ Icc 1 n, k * (w k * d k) - (m - 1) * ∑ k ∈ Icc 1 n, w k * d k := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  have := mul_pos (hw n hnn) dn
  nlinarith

/-- Jensen's inequality. -/
lemma household_jensen (hE : IsMean E) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) {G : ℕ → ℝ}
    (hG : ∀ v, 0 ≤ G v) {r : ℝ} (hr : 1 ≤ r) :
    household E p n G ^ r ≤ household E p n fun v => G v ^ r := by
  have nn : ∀ {K : ℕ → ℝ}, (∀ v, 0 ≤ K v) → 0 ≤ household E p n K := fun {K} hK => by
    have := household_mono hE h0 h1 (n := n) (F := fun v => 0 * (fun _ => 1) v) (G := K)
      fun v _ => by simpa using hK v
    rwa [household_smul hE, zero_mul] at this
  set a := household E p n G with ha
  rcases (nn hG).eq_or_lt with h | h
  · rw [← ha] at h
    rw [← h, Real.zero_rpow (by linarith)]
    exact nn fun v => Real.rpow_nonneg (hG v) r
  · rw [← ha] at h
    have t : ∀ v ≤ n, (a ^ r * r / a) * G v + (a ^ r * (1 - r)) * (fun _ => 1) v ≤ G v ^ r :=
      fun v _ => by
        have := one_add_mul_self_le_rpow_one_add (s := G v / a - 1)
          (by have := div_nonneg (hG v) h.le; linarith) hr
        rw [add_sub_cancel, Real.div_rpow (hG v) h.le, le_div_iff₀ (Real.rpow_pos_of_pos h r)] at this
        refine le_trans (le_of_eq ?_) this
        field_simp; ring
    have := household_mono hE h0 h1 t
    rw [household_lin hE, household_one hE, ← ha] at this
    refine le_trans (le_of_eq ?_) this
    field_simp; ring

/-- What is used of the larger local rate during the first epidemic: `ψ_k = E y^k` for the larger rate,
`φ_k` for the ordinary rate. -/
structure Stronger (φ : ℕ → ℝ) (E : (ℝ → ℝ) → ℝ) : Prop where
  isMean : IsMean E
  pos : ∀ k, 0 < E fun y => y ^ k
  lt : ∀ k, 1 ≤ k → (E fun y => y ^ k) < φ k
  ratio : ∀ j k : ℕ, 1 ≤ j → j < k →
    ((E fun y => y ^ j) / φ j) ^ ((k : ℝ) / j) ≤ (E fun y => y ^ k) / φ k

/-- The threshold parameter for the next epidemic, which has the ordinary local rate (`φ`), after a
first epidemic with another local rate (`ψ`). For `ψ = φ` this is `RDI`. -/
def Rnext (φ ψ : ℕ → ℝ) (c : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  ∑ v ∈ range (n + 1), P ψ p n v * (((n - v : ℕ) : ℝ) / n * mu φ (n - v) * c)

/-- The change of measure: `E^(k) (ψ_k/φ_k)^v`, where `v` persons of `n - k` are infected. -/
def H (φ : ℕ → ℝ) (E : (ℝ → ℝ) → ℝ) (p : ℝ) (n k : ℕ) : ℝ :=
  household (tilt E k) p (n - k) fun v => ((E fun y => y ^ k) / φ k) ^ v

/-- The mean of `C(S',k) φ_k^(S'-k)` over the survivors `S'` of the first epidemic with more infection
inside the household. -/
theorem mean_P_stronger (h : Admissible φ) (hs : Stronger φ E) {p : ℝ} (hp : 0 < p) {n k : ℕ}
    (hk : k ≤ n) : ∑ v ∈ range (n + 1), P (fun k => E fun y => y ^ k) p n v *
      ((n - v).choose k * φ k ^ (n - v - k)) = n.choose k * (φ k ^ (n - k) * p ^ k * H φ E p n k) := by
  rw [P_is_law hs.isMean hs.pos hp, household_choose hs.isMean (hs.pos k) _ _ hk]
  suffices e : household (tilt E k) p (n - k) (fun v => (E fun y => y ^ k) ^ v * φ k ^ (n - k - v)) =
      φ k ^ (n - k) * H φ E p n k by rw [e]; ring
  rw [H, ← household_smul (tilt_isMean hs.isMean (hs.pos k))]
  refine household_congr _ _ fun v hv => ?_
  have := (h.pos k).ne'
  rw [div_pow, show φ k ^ (n - k) = φ k ^ v * φ k ^ (n - k - v) by rw [← pow_add]; congr 1; omega]
  field_simp

lemma ratio_pos (h : Admissible φ) (hs : Stronger φ E) (k : ℕ) : 0 < (E fun y => y ^ k) / φ k :=
  div_pos (hs.pos k) (h.pos k)

lemma ratio_lt (h : Admissible φ) (hs : Stronger φ E) {k : ℕ} (hk : 1 ≤ k) :
    (E fun y => y ^ k) / φ k < 1 := (div_lt_one (h.pos k)).2 (hs.lt k hk)

lemma H_top (φ : ℕ → ℝ) (E : (ℝ → ℝ) → ℝ) (p : ℝ) (n : ℕ) : H φ E p n n = 1 := by
  simp [H, household, Bern, outbreak_zero]

lemma H_le (h : Admissible φ) (hs : Stronger φ E) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n k : ℕ}
    (hk : 1 ≤ k) : H φ E p n k ≤ 1 := by
  rw [← household_one (tilt_isMean hs.isMean (hs.pos k)) p (n - k)]
  exact household_mono (tilt_isMean hs.isMean (hs.pos k)) h0 h1 fun v _ =>
    pow_le_one₀ (ratio_pos h hs k).le (ratio_lt h hs hk).le

lemma H_lt (h : Admissible φ) (hs : Stronger φ E) {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) {n : ℕ}
    (hn : 2 ≤ n) : H φ E p n 1 < 1 := by
  have hT := tilt_isMean hs.isMean (hs.pos 1)
  have anti : Antitone fun v : ℕ => ((E fun y => y ^ 1) / φ 1) ^ v :=
    pow_right_anti₀ (ratio_pos h hs 1).le (ratio_lt h hs le_rfl).le
  refine (household_anti hT h0 h1.le anti (by omega : 1 ≤ n - 1)).trans_lt ?_
  have e : household (tilt E 1) p 1 (fun v : ℕ => ((E fun y => y ^ 1) / φ 1) ^ v) =
      p + (1 - p) * ((E fun y => y ^ 1) / φ 1) := by
    have a : outbreak (tilt E 1) 1 0 (fun v : ℕ => ((E fun y => y ^ 1) / φ 1) ^ (v + 1)) =
        (E fun y => y ^ 1) / φ 1 := by
      rw [outbreak_succ]
      simp only [Bern, outbreak_zero, zero_add, range_one, sum_singleton, add_zero]
      have := hT.const_mul ((E fun y => y ^ 1) / φ 1) (f := fun _ => 1) continuous_const
      rw [hT.one, mul_one] at this
      simpa using this
    simp [household, Bern, sum_range_succ, outbreak_zero] at a ⊢
    rw [a]; exact Or.inl rfl
  rw [e]
  nlinarith [ratio_lt h hs le_rfl]

/-- The `k`-th root of `R_k = (p'/p)^k H_k` increases. Here `x = p'/p`. -/
lemma root_mono (h : Admissible φ) (hs : Stronger φ E) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n j k : ℕ}
    (hj : 1 ≤ j) (hjk : j < k) {x : ℝ} (hx : 0 < x) (hR : 1 ≤ x ^ j * H φ E p n j) :
    1 ≤ x ^ k * H φ E p n k := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hr : (1 : ℝ) ≤ (k : ℝ) / j := (one_le_div hj0).2 (by exact_mod_cast hjk.le)
  have hTk := tilt_isMean hs.isMean (hs.pos k)
  set a := (E fun y => y ^ j) / φ j with ha
  set b := (E fun y => y ^ k) / φ k with hb
  have a0 : 0 < a := ratio_pos h hs j
  have anti : Antitone fun v : ℕ => a ^ v := pow_right_anti₀ a0.le (ratio_lt h hs hj).le
  have s1 : H φ E p n j ≤ household (tilt E k) p (n - k) fun v => a ^ v :=
    (household_tilt hs.isMean hs.pos hjk.le h0 h1 _ anti).trans
      (household_anti hTk h0 h1 anti (by omega))
  have hH : 0 < H φ E p n j := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (pow_pos hx j).le (not_lt.1 hc)
    linarith
  have s2 : H φ E p n j ^ ((k : ℝ) / j) ≤ H φ E p n k := by
    refine (Real.rpow_le_rpow hH.le s1 (by linarith)).trans
      ((household_jensen hTk h0 h1 _ (fun v => pow_nonneg a0.le v) hr).trans ?_)
    refine household_mono hTk h0 h1 fun v _ => ?_
    have : (a ^ v) ^ ((k : ℝ) / j) = (a ^ ((k : ℝ) / j)) ^ v := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul a0.le, mul_comm, Real.rpow_mul a0.le,
        Real.rpow_natCast]
    rw [this]
    exact pow_le_pow_left₀ (Real.rpow_nonneg a0.le _) (hs.ratio j k hj hjk) v
  have s3 : (1 : ℝ) ≤ (x ^ j * H φ E p n j) ^ ((k : ℝ) / j) := Real.one_le_rpow hR (by linarith)
  have s4 : (x ^ j) ^ ((k : ℝ) / j) = x ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, mul_div_cancel₀ _ hj0.ne', Real.rpow_natCast]
  rw [Real.mul_rpow (pow_pos hx j).le hH.le, s4] at s3
  exact s3.trans (mul_le_mul_of_nonneg_left s2 (pow_pos hx k).le)

/-- `Rnext` in the weights `β_k C(n,k)`. -/
lemma Rnext_eq (h : Admissible φ) (hs : Stronger φ E) (c : ℝ) (n : ℕ) {p : ℝ} (hp : 0 < p) :
    Rnext φ (fun k => E fun y => y ^ k) c n p = c / n * ∑ k ∈ Icc 1 n,
      k * (beta φ k * n.choose k * (φ k ^ (n - k) * p ^ k * H φ E p n k)) := by
  have h2 := (swap φ (n := n) (fun v => P (fun k => E fun y => y ^ k) p n v) _
    fun k hk => mean_P_stronger h hs hp hk).2
  rw [← to_Icc (fun k => (k : ℝ) * (beta φ k * n.choose k * (φ k ^ (n - k) * p ^ k * H φ E p n k)))
    (by simp)]
  simp only [mul_assoc (beta φ _)]
  rw [← h2, Rnext, mul_sum]
  exact sum_congr rfl fun v _ => by ring

/-- The mean number of survivors. -/
lemma mean_S_stronger (h : Admissible φ) (hs : Stronger φ E) {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) :
    ∑ k ∈ Icc 1 n, beta φ k * n.choose k * (φ k ^ (n - k) * p ^ k * H φ E p n k) =
      (1 - infected (fun k => E fun y => y ^ k) n p) * n := by
  have h1 := (swap φ (n := n) (fun v => P (fun k => E fun y => y ^ k) p n v) _
    fun k hk => mean_P_stronger h hs hp hk).1
  rw [← to_Icc (fun k => beta φ k * n.choose k * (φ k ^ (n - k) * p ^ k * H φ E p n k))
    (by simp [beta_zero]), sum_congr rfl fun k _ => by rw [mul_assoc (beta φ k)], ← h1]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have s1 : ∑ v ∈ range (n + 1), P (fun k => E fun y => y ^ k) p n v = 1 := by
    have := P_is_law hs.isMean hs.pos hp n fun _ => 1
    rw [household_one hs.isMean] at this
    simpa using this
  have e : ∑ v ∈ range (n + 1), P (fun k => E fun y => y ^ k) p n v * ((n - v : ℕ) : ℝ) =
      n * ∑ v ∈ range (n + 1), P (fun k => E fun y => y ^ k) p n v -
        ∑ v ∈ range (n + 1), v * P (fun k => E fun y => y ^ k) p n v := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    have hv : v ≤ n := by have := mem_range.1 hv; omega
    push_cast [hv]; ring
  rw [e, s1, infected]
  field_simp

/-- **One household, more infection inside**, with an explicit gap. If the first epidemic with the larger
local rate (escape probability `p'`) infects at most as many persons as the ordinary one (`p`), then
the threshold parameter for the next epidemic is larger after it. -/
theorem RDI_add_gap_le_Rnext (h : Admissible φ) (hs : Stronger φ E) {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn : 2 ≤ n) {p p' : ℝ} (hp0 : 0 < p) (hp0' : 0 < p') (hp1' : p' < 1)
    (hz : infected (fun k => E fun y => y ^ k) n p' ≤ infected φ n p) :
    p < p' ∧ RDI φ c n p + c / n * (beta φ n * (p' ^ n - p ^ n)) ≤
      Rnext φ (fun k => E fun y => y ^ k) c n p' := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnn : n ∈ Icc 1 n := mem_Icc.2 ⟨by omega, le_rfl⟩
  have h1n : 1 ∈ Icc 1 n := mem_Icc.2 ⟨le_rfl, by omega⟩
  set w : ℕ → ℝ := fun k => beta φ k * n.choose k * (φ k ^ (n - k) * p ^ k) with hw
  set d : ℕ → ℝ := fun k => (p' / p) ^ k * H φ E p' n k - 1 with hd
  have wpos : ∀ k ∈ Icc 1 n, 0 < w k := fun k hk =>
    mul_pos (mul_pos (beta_pos h.zero h.anti (mem_Icc.1 hk).1)
      (by exact_mod_cast Nat.choose_pos (mem_Icc.1 hk).2))
      (mul_pos (pow_pos (h.pos k) _) (pow_pos hp0 k))
  have wd : ∀ k, w k * d k = beta φ k * n.choose k * (φ k ^ (n - k) * p' ^ k * H φ E p' n k) - w k :=
    fun k => by
      simp only [hw, hd, div_pow]
      have := (pow_pos hp0 k).ne'
      field_simp
  have sum0 : 0 ≤ ∑ k ∈ Icc 1 n, w k * d k := by
    simp only [wd, sum_sub_distrib]
    rw [mean_S_stronger h hs (by omega) hp0', mean_S h (by omega) hp0, ← sub_mul]
    exact mul_nonneg (by linarith) hn0.le
  have x0 : 0 < p' / p := div_pos hp0' hp0
  have hpp : p < p' := by
    by_contra hc'
    have x1 : p' / p ≤ 1 := (div_le_one hp0).2 (not_lt.1 hc')
    have le1 : ∀ k ∈ Icc 1 n, w k * d k ≤ 0 := fun k hk => by
      refine mul_nonpos_of_nonneg_of_nonpos (wpos k hk).le (sub_nonpos.2 ?_)
      have a := H_le h hs hp0'.le hp1'.le (n := n) (mem_Icc.1 hk).1
      have b := pow_le_one₀ (n := k) x0.le x1
      calc _ ≤ (p' / p) ^ k * 1 := mul_le_mul_of_nonneg_left a (pow_pos x0 k).le
        _ ≤ 1 := by rwa [mul_one]
    have lt1 : w 1 * d 1 < 0 := by
      refine mul_neg_of_pos_of_neg (wpos 1 h1n) (sub_neg.2 ?_)
      have a := H_lt h hs hp0'.le hp1' hn
      rw [pow_one]
      calc _ < p' / p * 1 := mul_lt_mul_of_pos_left a x0
        _ ≤ 1 := by rwa [mul_one]
    have := sum_lt_sum le1 ⟨1, h1n, lt1⟩
    simp only [sum_const_zero] at this
    linarith
  refine ⟨hpp, ?_⟩
  have dn : d n = (p' / p) ^ n - 1 := by simp only [hd, H_top, mul_one]
  have dpos : 0 < d n := by
    rw [dn]; exact sub_pos.2 (one_lt_pow₀ ((one_lt_div hp0).2 hpp) (by omega))
  have key := one_sign (by omega) wpos dpos (fun j hj k _ hjk h' => by
    have := root_mono h hs hp0'.le hp1'.le (n := n) (mem_Icc.1 hj).1 hjk x0 (by simpa [hd] using h')
    simpa [hd] using this) sum0
  have wn : w n * d n = beta φ n * (p' ^ n - p ^ n) := by
    rw [dn]; simp only [hw, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, div_pow]
    have := (pow_pos hp0 n).ne'
    field_simp
  rw [wn] at key
  rw [RDI_eq h c n hp0, Rnext_eq h hs c n hp0', ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos hc hn0).le
  simp only [wd, mul_sub, sum_sub_distrib] at key
  linarith

/-! ## 11. Infectious periods, and the conjecture on more infection inside the household -/

/-- The mean of `f y` for `y = e^(-λ T)`, the probability that an infected person does not infect a given
other person. -/
def periodMean (Pr : Measure Ω) (T : Ω → ℝ) (lam : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ ω, f (Real.exp (-(lam * T ω))) ∂Pr

lemma periodMean_pow (Pr : Measure Ω) (T : Ω → ℝ) (lam : ℝ) :
    (fun k => periodMean Pr T lam fun y => y ^ k) = phi Pr T lam := by
  funext k
  rw [periodMean, phi]; congr 1; funext ω
  rw [← Real.exp_nat_mul]; congr 1; ring

lemma exp_le_one {Pr : Measure Ω} {T : Ω → ℝ} (h0 : ∀ᵐ ω ∂Pr, 0 ≤ T ω) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ω ∂Pr, Real.exp (-(x * T ω)) ≤ 1 := h0.mono fun ω h => by
  rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hx h])

section period
variable {Pr : Measure Ω} [IsProbabilityMeasure Pr] {T : Ω → ℝ} (hT : AEMeasurable T Pr)
  (h0 : ∀ᵐ ω ∂Pr, 0 ≤ T ω)
include hT h0

lemma integrable_comp {lam : ℝ} (hl : 0 ≤ lam) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun ω => f (Real.exp (-(lam * T ω)))) Pr := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound
    (hf.measurable.comp_aemeasurable ((hT.const_mul lam).neg).exp).aestronglyMeasurable C
    ((exp_le_one h0 hl).mono fun ω h => hC _ ⟨(Real.exp_pos _).le, h⟩)

lemma periodMean_isMean {lam : ℝ} (hl : 0 ≤ lam) : IsMean (periodMean Pr T lam) where
  one := by simp [periodMean]
  lin a b f g hf hg := by
    simp only [periodMean]
    rw [integral_add ((integrable_comp hT h0 hl hf).const_mul a)
      ((integrable_comp hT h0 hl hg).const_mul b), integral_const_mul, integral_const_mul]
  mono f g hf hg h := integral_mono_ae (integrable_comp hT h0 hl hf) (integrable_comp hT h0 hl hg)
    ((exp_le_one h0 hl).mono fun ω h1 => h _ (Real.exp_pos _).le h1)

lemma integrable_exp {x : ℝ} (hx : 0 ≤ x) : Integrable (fun ω => Real.exp (-(x * T ω))) Pr :=
  integrable_comp hT h0 hx continuous_id

lemma integral_exp_pos' {x : ℝ} (hx : 0 ≤ x) : 0 < ∫ ω, Real.exp (-(x * T ω)) ∂Pr :=
  integral_exp_pos (integrable_exp hT h0 hx)

/-- `ln E e^(-x T)` is convex (Hölder's inequality). -/
lemma convex_log : ConvexOn ℝ (Set.Ioi 0) fun x => Real.log (∫ ω, Real.exp (-(x * T ω)) ∂Pr) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx : 0 < x := hx
  have hy : 0 < y := hy
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha
  · simp at hab; subst hab; simp
  rcases hb.eq_or_lt with rfl | hb
  · simp at hab; subst hab; simp
  have hpq : (a⁻¹).HolderConjugate b⁻¹ := Real.HolderConjugate.inv_inv ha hb hab
  have ex : ∀ {u v : ℝ} (ω : Ω), 0 < u → Real.exp (-(u * v * T ω)) ^ u⁻¹ = Real.exp (-(v * T ω)) :=
    fun ω hu => by rw [← Real.exp_mul]; congr 1; field_simp
  have mem : ∀ {u v : ℝ}, 0 < u → 0 < v →
      MemLp (fun ω => Real.exp (-(u * v * T ω))) (ENNReal.ofReal u⁻¹) Pr := fun hu hv =>
    MemLp.of_bound (integrable_exp hT h0 (mul_pos hu hv).le).aestronglyMeasurable 1
      ((exp_le_one h0 (mul_pos hu hv).le).mono fun ω h => by
        rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (μ := Pr)
    (f := fun ω => Real.exp (-(a * x * T ω))) (g := fun ω => Real.exp (-(b * y * T ω)))
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le) (mem ha hx) (mem hb hy)
  simp only [ex _ ha, ex _ hb, one_div, inv_inv] at H
  have Mx := integral_exp_pos' hT h0 hx.le
  have My := integral_exp_pos' hT h0 hy.le
  have e : ∀ ω, Real.exp (-(a * x * T ω)) * Real.exp (-(b * y * T ω)) =
      Real.exp (-((a * x + b * y) * T ω)) := fun ω => by rw [← Real.exp_add]; congr 1; ring
  simp only [e] at H
  have Mz := integral_exp_pos' hT h0 (add_pos (mul_pos ha hx) (mul_pos hb hy)).le
  have := Real.log_le_log Mz H
  rwa [Real.log_mul (Real.rpow_pos_of_pos Mx a).ne' (Real.rpow_pos_of_pos My b).ne',
    Real.log_rpow Mx, Real.log_rpow My] at this

/-- A larger local rate has all properties that are used. -/
theorem stronger_period (h1 : ¬ ∀ᵐ ω ∂Pr, T ω = 0) {lam lam' : ℝ} (hL : 0 < lam) (hl : lam < lam') :
    Stronger (phi Pr T lam) (periodMean Pr T lam') := by
  have hL' := hL.trans hl
  have A := admissible_phi hT h0 h1 hL
  have A' := admissible_phi hT h0 h1 hL'
  have e : ∀ k : ℕ, periodMean Pr T lam' (fun y => y ^ k) = phi Pr T lam' k :=
    fun k => congrFun (periodMean_pow Pr T lam') k
  have ph : ∀ (l : ℝ) (k : ℕ), phi Pr T l k = ∫ ω, Real.exp (-((l * k) * T ω)) ∂Pr := fun l k => rfl
  have conv := convex_log hT h0
  -- the ratio of two values, by slopes of the convex function
  have key : ∀ j k : ℕ, 1 ≤ j → j < k → (k : ℝ) / j * (Real.log (phi Pr T lam' j) -
      Real.log (phi Pr T lam j)) ≤ Real.log (phi Pr T lam' k) - Real.log (phi Pr T lam k) :=
    fun j k hj hjk => by
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
      have hk0 := hj0.trans hjk'
      have a1 : lam * j < lam' * j := mul_lt_mul_of_pos_right hl hj0
      have a2 : lam' * j < lam' * k := mul_lt_mul_of_pos_left hjk' hL'
      have a3 : lam * j < lam * k := mul_lt_mul_of_pos_left hjk' hL
      have a4 : lam * k < lam' * k := mul_lt_mul_of_pos_right hl hk0
      have mj : lam * j ∈ Set.Ioi (0 : ℝ) := mul_pos hL hj0
      have mj' : lam' * j ∈ Set.Ioi (0 : ℝ) := mul_pos hL' hj0
      have mk : lam * k ∈ Set.Ioi (0 : ℝ) := mul_pos hL hk0
      have mk' : lam' * k ∈ Set.Ioi (0 : ℝ) := mul_pos hL' hk0
      have s1 := conv.secant_mono mj mj' mk' a1.ne' (a1.trans a2).ne' a2.le
      have s2 := conv.secant_mono mk' mj mk (a3.trans a4).ne a4.ne a3.le
      simp only [← ph] at s1 s2
      rw [← neg_div_neg_eq, neg_sub, neg_sub, ← neg_div_neg_eq (Real.log (phi Pr T lam k) - _),
        neg_sub, neg_sub] at s2
      have s := s1.trans s2
      rw [show lam' * j - lam * j = (lam' - lam) * j by ring,
        show lam' * k - lam * k = (lam' - lam) * k by ring,
        div_le_div_iff₀ (mul_pos (sub_pos.2 hl) hj0) (mul_pos (sub_pos.2 hl) hk0)] at s
      rw [div_mul_eq_mul_div, div_le_iff₀ hj0]
      have hd : 0 < lam' - lam := sub_pos.2 hl
      refine le_of_mul_le_mul_left ?_ hd
      linarith
  have lt : ∀ k : ℕ, 1 ≤ k → phi Pr T lam' k < phi Pr T lam k := fun k hk => by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have m : ∀ {l : ℝ}, 0 < l → Integrable (fun ω => Real.exp (-(l * k * T ω))) Pr := fun hl =>
      integrable_exp hT h0 (mul_pos hl hk0).le
    rw [← sub_pos, phi, phi, ← integral_sub (m hL) (m hL')]
    have hlk : lam * k < lam' * k := mul_lt_mul_of_pos_right hl hk0
    have nn : 0 ≤ᵐ[Pr] fun ω => Real.exp (-(lam * k * T ω)) - Real.exp (-(lam' * k * T ω)) :=
      h0.mono fun ω h => sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right hlk.le h)))
    refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun hz => h1 ?_
    refine ((integral_eq_zero_iff_of_nonneg_ae nn ((m hL).sub (m hL'))).1 hz.symm).mono fun ω h => ?_
    have h2 := Real.exp_injective (sub_eq_zero.1 h)
    have h3 : (lam' * k - lam * k) * T ω = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left (sub_pos.2 hlk).ne'
  refine ⟨periodMean_isMean hT h0 hL'.le, fun k => by rw [e]; exact A'.pos k,
    fun k hk => by rw [e]; exact lt k hk, fun j k hj hjk => ?_⟩
  rw [e, e]
  have pj := div_pos (A'.pos j) (A.pos j)
  have pk := div_pos (A'.pos k) (A.pos k)
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos pj _) pk, Real.log_rpow pj,
    Real.log_div (A'.pos j).ne' (A.pos j).ne', Real.log_div (A'.pos k).ne' (A.pos k).ne']
  exact key j k hj hjk

end period

/-- `z` is the level after a first epidemic with another local rate (`ψ`), whose global rate is multiplied
by some `κ > 0`: the epidemic infects the fraction `z > 0`, and then the threshold parameter for the
next epidemic, with the ordinary rates, is `1`. -/
def IsLevelAfter (φ ψ : ℕ → ℝ) (c : ℝ) (n : ℕ) (κ z : ℝ) : Prop :=
  0 < κ ∧ 0 < z ∧ infected ψ n (Real.exp (-(κ * c * z))) = z ∧
    Rnext φ ψ c n (Real.exp (-(κ * c * z))) = 1

/-- **More infection inside the household during the first epidemic gives a higher level**, for every
local rate `λ' > λ_L` and every factor `κ` of the global rate. -/
theorem level_after_gt {Pr : Measure Ω} [IsProbabilityMeasure Pr] {T : Ω → ℝ}
    (hT : AEMeasurable T Pr) (h0 : ∀ᵐ ω ∂Pr, 0 ≤ T ω) (h1 : ¬ ∀ᵐ ω ∂Pr, T ω = 0)
    (hi : Integrable T Pr) {lamL lamG lam' : ℝ} (hL : 0 < lamL) (hG : 0 < lamG) (hl : lamL < lam')
    {n : ℕ} (hn : 2 ≤ n) {κ hD z : ℝ}
    (hd : IsDiseaseLevel (phi Pr T lamL) (lamG * ∫ ω, T ω ∂Pr) n hD)
    (hz : IsLevelAfter (phi Pr T lamL) (phi Pr T lam') (lamG * ∫ ω, T ω ∂Pr) n κ z) : hD < z := by
  have hc : 0 < lamG * ∫ ω, T ω ∂Pr := by
    refine mul_pos hG (lt_of_le_of_ne (integral_nonneg_of_ae h0) fun h => h1 ?_)
    exact (integral_eq_zero_iff_of_nonneg_ae h0 hi).1 h.symm
  set c := lamG * ∫ ω, T ω ∂Pr
  obtain ⟨κ', hκ', _, hpos, hinf, hR⟩ := hd
  obtain ⟨hκ, hz0, hinf', hR'⟩ := hz
  have hA := admissible_phi hT h0 h1 hL
  have hs := stronger_period hT h0 h1 hL hl
  rw [← periodMean_pow Pr T lam'] at hinf' hR'
  by_contra hle
  obtain ⟨g1, g2⟩ := RDI_add_gap_le_Rnext hA hs hc hn (Real.exp_pos (-(κ' * c * hD)))
    (Real.exp_pos (-(κ * c * z))) (exp_neg_lt (by positivity))
    (by rw [hinf, hinf']; exact not_lt.1 hle)
  rw [hR, hR'] at g2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have := mul_pos (div_pos hc hn0) (mul_pos (beta_pos hA.zero hA.anti (by omega : 1 ≤ n))
    (sub_pos.2 (pow_lt_pow_left₀ g1 (Real.exp_pos _).le (by omega : n ≠ 0))))
  linarith

/-- The factor of the local rate if the global rate is multiplied by `α` and the mean number of contacts
of a person stays the same: `β(α) = 1 + λ_G (1 - α) / (λ_L (n - 1))`. -/
def localFactor (lamL lamG : ℝ) (n : ℕ) (α : ℝ) : ℝ := 1 + lamG * (1 - α) / (lamL * (n - 1))

/-- The level of the thesis of L. Critcher (2025), Section 6.2.1: the first epidemic has the rates
`α λ_G` and `β(α) λ_L` with `0 < α < 1`, and after it the next epidemic, with the rates `λ_G` and `λ_L`,
has the threshold parameter `1`. -/
def IsThesisLevel (Pr : Measure Ω) (T : Ω → ℝ) (lamL lamG : ℝ) (n : ℕ) (z : ℝ) : Prop :=
  ∃ α, 0 < α ∧ α < 1 ∧ IsLevelAfter (phi Pr T lamL) (phi Pr T (localFactor lamL lamG n α * lamL))
    (lamG * ∫ ω, T ω ∂Pr) n α z

/-- **Conjecture 6.2 of the thesis of L. Critcher (2025)**, for every household size `n ≥ 2` and every
infectious period `T` with finite mean (nonnegative, not almost surely `0`). It holds for every `α`
that satisfies the definition. -/
theorem more_infection_inside {Pr : Measure Ω} [IsProbabilityMeasure Pr] {T : Ω → ℝ}
    (hT : AEMeasurable T Pr) (h0 : ∀ᵐ ω ∂Pr, 0 ≤ T ω) (h1 : ¬ ∀ᵐ ω ∂Pr, T ω = 0)
    (hi : Integrable T Pr) {lamL lamG : ℝ} (hL : 0 < lamL) (hG : 0 < lamG) {n : ℕ} (hn : 2 ≤ n)
    {hD hS : ℝ} (hd : IsDiseaseLevel (phi Pr T lamL) (lamG * ∫ ω, T ω ∂Pr) n hD)
    (hs : IsThesisLevel Pr T lamL lamG n hS) : hD < hS := by
  obtain ⟨α, _, hα, h⟩ := hs
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : 1 < localFactor lamL lamG n α := by
    have := div_pos (mul_pos hG (sub_pos.2 hα)) (mul_pos hL hn1)
    rw [localFactor]; linarith
  exact level_after_gt hT h0 h1 hi hL hG (by nlinarith) hn hd h

/-- The system (2.5) gives the law of the epidemic in one household, and formula (2.2) the mean size of
an outbreak, for every infectious period. -/
theorem formulas_describe_epidemic {Pr : Measure Ω} [IsProbabilityMeasure Pr] {T : Ω → ℝ}
    (hT : AEMeasurable T Pr) (h0 : ∀ᵐ ω ∂Pr, 0 ≤ T ω) (h1 : ¬ ∀ᵐ ω ∂Pr, T ω = 0) {lam : ℝ}
    (hL : 0 < lam) (n : ℕ) :
    (∀ p, 0 < p → ∀ u ≤ n, P (phi Pr T lam) p n u =
      household (periodMean Pr T lam) p n fun v => if v = u then 1 else 0) ∧
    mu (phi Pr T lam) (n + 1) = outbreak (periodMean Pr T lam) 1 n fun v => (v : ℝ) + 1 := by
  have hE := periodMean_isMean hT h0 hL.le
  have hpos : ∀ k, 0 < periodMean Pr T lam fun y => y ^ k := fun k => by
    rw [congrFun (periodMean_pow Pr T lam) k]; exact (admissible_phi hT h0 h1 hL).pos k
  rw [← periodMean_pow Pr T lam]
  refine ⟨fun p hp u hu => ?_, mu_is_mean hE hpos n⟩
  rw [← P_is_law hE hpos hp n]
  simp [Nat.lt_succ_of_le hu]

end HouseholdHerdImmunity

#print axioms HouseholdHerdImmunity.beta_eq
#print axioms HouseholdHerdImmunity.P_eq
#print axioms HouseholdHerdImmunity.one_sign_change
#print axioms HouseholdHerdImmunity.beta_pos
#print axioms HouseholdHerdImmunity.RU_add_gap_le_RDI
#print axioms HouseholdHerdImmunity.admissible_phi
#print axioms HouseholdHerdImmunity.herd_immunity
#print axioms HouseholdHerdImmunity.levels_exist
#print axioms HouseholdHerdImmunity.household_choose
#print axioms HouseholdHerdImmunity.P_is_law
#print axioms HouseholdHerdImmunity.mu_is_mean
#print axioms HouseholdHerdImmunity.RDI_add_gap_le_Rnext
#print axioms HouseholdHerdImmunity.stronger_period
#print axioms HouseholdHerdImmunity.level_after_gt
#print axioms HouseholdHerdImmunity.more_infection_inside
#print axioms HouseholdHerdImmunity.formulas_describe_epidemic
