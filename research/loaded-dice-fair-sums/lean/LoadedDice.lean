import Mathlib

/-!
# Loaded dice with the sum law of fair dice

A die with `k` sides is a function `p : Fin k → ℝ` with `p i ≥ 0` and `∑ i, p i = 1`; `p i` is the
probability of the side `i + 1`. `r` dice are thrown independently. When can loaded dice have exactly the
sum law of `r` fair dice? For `r ≥ 2`:

* `all_loaded_iff`: all `r` dice loaded: if and only if `k ≥ 12`, or `k = 10` and `r` is even.
* `some_loaded_iff`: at least one die loaded: if and only if `k = 10` or `k ≥ 12`.
* `all_loaded_positive_iff`: all dice loaded and all probabilities positive: if and only if `k ≥ 13`, or
  `k = 12` and `r` is even.
* `some_loaded_positive_iff`: at least one die loaded and all probabilities positive: iff `k ≥ 12`.
* `twoDice_spec`, `threeDice_spec`: explicit examples with twelve sides.

In the proof, `q k j = 1 - η_j x + x²` with `η_j = 2 cos(2jπ/k)`, and `geom k = 1 + x + … + x^(k-1)`.
-/

open Polynomial Finset
noncomputable section
namespace LoadedDice

/-! ## Definitions -/

/-- `p` is a die with `k` sides: `p i` is the probability of the side `i + 1`. Some may be 0. -/
structure IsDie {k : ℕ} (p : Fin k → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum_eq_one : ∑ i, p i = 1

/-- The fair die. A die `p` is loaded if `p ≠ fair k`. -/
def fair (k : ℕ) : Fin k → ℝ := fun _ => 1 / k

/-- The law of the sum of `r` independent dice: the probability that the sum of the numbers shown is `s`,
as the sum over all outcomes `ω`. The die `i` shows the number `ω i + 1`. -/
def sumLaw {r k : ℕ} (p : Fin r → Fin k → ℝ) (s : ℕ) : ℝ :=
  ∑ ω : Fin r → Fin k, if ∑ i, ((ω i : ℕ) + 1) = s then ∏ i, p i (ω i) else 0

/-- `p` consists of `r` dice, and their sum has the same law as the sum of `r` fair dice. -/
structure BehavesLikeFair {r k : ℕ} (p : Fin r → Fin k → ℝ) : Prop where
  isDie : ∀ i, IsDie (p i)
  law : ∀ s, sumLaw p s = sumLaw (fun _ : Fin r => fair k) s

/-! ## Polynomials -/

/-- The polynomial `p_1 + p_2 x + … + p_k x^(k-1)` of a die. -/
def diePoly {k : ℕ} (p : Fin k → ℝ) : ℝ[X] := ∑ i, C (p i) * X ^ (i : ℕ)

/-- `1 + x + … + x^(k-1)` -/
def geom (k : ℕ) : ℝ[X] := ∑ i ∈ range k, X ^ i

lemma prod_diePoly {r k : ℕ} (p : Fin r → Fin k → ℝ) :
    ∏ i, diePoly (p i) = ∑ ω : Fin r → Fin k, C (∏ i, p i (ω i)) * X ^ (∑ i, (ω i : ℕ)) := by
  simp only [diePoly, Finset.prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib, map_prod,
    prod_pow_eq_pow_sum]

/-- The sum law consists of the coefficients of the product of the polynomials. (The numbers on the sides
start with 1, so the sum `s + r` belongs to `x^s`.) -/
theorem sumLaw_eq_coeff {r k : ℕ} (p : Fin r → Fin k → ℝ) (s : ℕ) :
    sumLaw p (s + r) = (∏ i, diePoly (p i)).coeff s := by
  rw [prod_diePoly, finsetSum_coeff, sumLaw]
  refine sum_congr rfl fun ω _ => ?_
  rw [coeff_C_mul_X_pow, sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_right_cancel_iff]
  simp only [eq_comm]

lemma sumLaw_eq_zero {r k : ℕ} (p : Fin r → Fin k → ℝ) {s : ℕ} (h : s < r) : sumLaw p s = 0 := by
  refine sum_eq_zero fun ω _ => if_neg ?_
  rw [sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

lemma sumLaw_eq_iff {r k : ℕ} (p p' : Fin r → Fin k → ℝ) :
    (∀ s, sumLaw p s = sumLaw p' s) ↔ ∏ i, diePoly (p i) = ∏ i, diePoly (p' i) := by
  constructor
  · intro h
    ext s
    rw [← sumLaw_eq_coeff, ← sumLaw_eq_coeff, h]
  · intro h s
    rcases lt_or_ge s r with hs | hs
    · rw [sumLaw_eq_zero p hs, sumLaw_eq_zero p' hs]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
      rw [sumLaw_eq_coeff, sumLaw_eq_coeff, h]

lemma diePoly_coeff {k : ℕ} (p : Fin k → ℝ) (i : Fin k) : (diePoly p).coeff i = p i := by
  simp only [diePoly, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
  simp

lemma diePoly_coeff_of_le {k : ℕ} (p : Fin k → ℝ) {t : ℕ} (h : k ≤ t) : (diePoly p).coeff t = 0 := by
  simp only [diePoly, finsetSum_coeff, coeff_C_mul_X_pow]
  exact sum_eq_zero fun i _ => if_neg (by omega)

lemma geom_coeff (k t : ℕ) : (geom k).coeff t = if t < k then 1 else 0 := by
  simp [geom, coeff_X_pow]

lemma diePoly_fair (k : ℕ) : diePoly (fair k) = C (1 / (k : ℝ)) * geom k := by
  rw [diePoly, geom, mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => C (1 / (k : ℝ)) * X ^ i)]
  rfl

lemma eval_diePoly {k : ℕ} (p : Fin k → ℝ) : (diePoly p).eval 1 = ∑ i, p i := by
  simp [diePoly, eval_finsetSum]

lemma law_iff {r k : ℕ} (p : Fin r → Fin k → ℝ) :
    (∀ s, sumLaw p s = sumLaw (fun _ : Fin r => fair k) s) ↔
      ∏ i, diePoly (p i) = (C (1 / (k : ℝ)) * geom k) ^ r := by
  rw [sumLaw_eq_iff]; simp [diePoly_fair]

/-! ## From polynomials to dice -/

/-- `r` polynomials with the property `Q` and the product `(1 + x + … + x^(k-1))^r` -/
def FairProduct (k : ℕ) (Q : ℝ[X] → Prop) (r : ℕ) : Prop :=
  ∃ P : Fin r → ℝ[X], (∀ i, Q (P i)) ∧ ∏ i, P i = geom k ^ r

lemma FairProduct.add {k r s : ℕ} {Q : ℝ[X] → Prop} (h : FairProduct k Q r) (h' : FairProduct k Q s) :
    FairProduct k Q (r + s) := by
  obtain ⟨P, hP, h1⟩ := h
  obtain ⟨P', hP', h1'⟩ := h'
  refine ⟨Fin.append P P', fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hP i
    · rw [Fin.append_right]; exact hP' i
  · rw [Fin.prod_univ_add]; simp [h1, h1', pow_add]

lemma FairProduct.even {k r : ℕ} {Q : ℝ[X] → Prop} (h : FairProduct k Q 2) (hr : Even r) : FairProduct k Q r := by
  obtain ⟨a, rfl⟩ := hr
  induction a with
  | zero => exact ⟨fun _ => 0, fun i => i.elim0, by simp⟩
  | succ a ih => rw [show a + 1 + (a + 1) = a + a + 2 by ring]; exact ih.add h

lemma FairProduct.all {k r : ℕ} {Q : ℝ[X] → Prop} (h : FairProduct k Q 2) (h3 : FairProduct k Q 3) (hr : 2 ≤ r) :
    FairProduct k Q r := by
  rcases Nat.even_or_odd r with he | ho
  · exact h.even he
  · obtain ⟨a, rfl⟩ := ho
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [show 2 * (b + 1) + 1 = 2 * b + 3 by ring]
    exact (h.even (even_two_mul b)).add h3

/-- The die with probabilities proportional to the coefficients of `P`. -/
def toDie (k : ℕ) (P : ℝ[X]) : Fin k → ℝ := fun t => P.coeff t / P.eval 1

lemma diePoly_toDie {k : ℕ} {P : ℝ[X]} (hd : ∀ t, k ≤ t → P.coeff t = 0) :
    diePoly (toDie k P) = C (P.eval 1)⁻¹ * P := by
  ext t
  rw [coeff_C_mul]
  rcases lt_or_ge t k with h | h
  · rw [show t = ((⟨t, h⟩ : Fin k) : ℕ) from rfl, diePoly_coeff, toDie, div_eq_inv_mul]
  · rw [diePoly_coeff_of_le _ h, hd t h, mul_zero]

lemma geom_eval (k : ℕ) : (geom k).eval 1 = k := by simp [geom, eval_finsetSum]

/-- Polynomials with non-negative coefficients and the right product give dice. -/
lemma behavesLikeFair_toDie {r k : ℕ} (hk : 0 < k) (P : Fin r → ℝ[X])
    (hd : ∀ i t, k ≤ t → (P i).coeff t = 0) (h0 : ∀ i t, 0 ≤ (P i).coeff t)
    (hP : ∏ i, P i = geom k ^ r) :
    (∀ i, 0 < (P i).eval 1) ∧ BehavesLikeFair fun i => toDie k (P i) := by
  have he : ∏ i, (P i).eval 1 = (k : ℝ) ^ r := by
    rw [← eval_prod, hP, eval_pow, geom_eval]
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hpos : ∀ i, 0 < (P i).eval 1 := fun i => by
    refine lt_of_le_of_ne ?_ fun h => ?_
    · rw [eval_eq_sum_range]; exact sum_nonneg fun t _ => by simpa using h0 i t
    · exact pow_ne_zero r hk' (he ▸ prod_eq_zero (mem_univ i) h.symm)
  refine ⟨hpos, ⟨fun i => ⟨fun t => div_nonneg (h0 i t) (hpos i).le, ?_⟩, ?_⟩⟩
  · rw [← eval_diePoly, diePoly_toDie (hd i), eval_mul, eval_C, inv_mul_cancel₀ (hpos i).ne']
  · rw [law_iff]
    simp only [diePoly_toDie (hd _), prod_mul_distrib, hP, ← map_prod, prod_inv_distrib, he]
    rw [mul_pow, ← C_pow]; simp

lemma toDie_ne_fair {k : ℕ} (hk : 1 < k) {P : ℝ[X]} (hP : 0 < P.eval 1) (h : P.coeff 0 ≠ P.coeff 1) :
    toDie k P ≠ fair k := by
  intro h'
  have a := congrFun h' ⟨0, by omega⟩
  have b := congrFun h' ⟨1, hk⟩
  rw [fair, ← show fair k ⟨1, hk⟩ = 1 / (k : ℝ) from rfl, ← b] at a
  exact h ((div_left_inj' hP.ne').1 a)

/-- All conditions on one factor: degree less than `k`, coefficients `≥ 0`, not the fair die. -/
def Loaded (k : ℕ) (P : ℝ[X]) : Prop :=
  (∀ t, k ≤ t → P.coeff t = 0) ∧ (∀ t, 0 ≤ P.coeff t) ∧ P.coeff 0 ≠ P.coeff 1

/-- In addition, all `k` coefficients are positive. -/
def Positive (k : ℕ) (P : ℝ[X]) : Prop := Loaded k P ∧ ∀ t < k, 0 < P.coeff t

/-! ## The quadratic factors and their cofactors -/

/-- `η_j = 2 cos(2jπ/k)` -/
def eta (k j : ℕ) : ℝ := 2 * Real.cos (2 * (j * Real.pi / k))

/-- `q_j = 1 - η_j x + x²` -/
def q (k j : ℕ) : ℝ[X] := X ^ 2 - C (eta k j) * X + 1

/-- The coefficients of `(1 + x + … + x^(k-1)) / q_j`. -/
def d (k j t : ℕ) : ℝ :=
  (Real.cos (j * Real.pi / k) - Real.cos ((2 * t + 3) * (j * Real.pi / k))) /
    (2 * Real.sin (j * Real.pi / k) * Real.sin (2 * (j * Real.pi / k)))

/-- The cofactor of `q_j`. -/
def cof (k j : ℕ) : ℝ[X] := ∑ t ∈ range (k - 2), C (d k j t) * X ^ t

lemma d_top {k j : ℕ} (hk : 2 ≤ k) : d k j (k - 2) = 0 ∧ d k j (k - 1) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  constructor
  · rw [d, Nat.cast_sub hk]
    rw [show (2 * ((k : ℝ) - (2 : ℕ)) + 3) * (j * Real.pi / k) = j * (2 * Real.pi) - j * Real.pi / k by
      push_cast; field_simp; ring, Real.cos_nat_mul_two_pi_sub]
    simp
  · rw [d, Nat.cast_sub (by omega)]
    rw [show (2 * ((k : ℝ) - (1 : ℕ)) + 3) * (j * Real.pi / k) = j * Real.pi / k + j * (2 * Real.pi) by
      push_cast; field_simp; ring, Real.cos_add_nat_mul_two_pi]
    simp

lemma cof_coeff {k j t : ℕ} (hk : 2 ≤ k) (ht : t < k) : (cof k j).coeff t = d k j t := by
  simp only [cof, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    obtain h | h : t = k - 2 ∨ t = k - 1 := by omega
    · rw [h, (d_top hk).1]
    · rw [h, (d_top hk).2]

lemma cof_coeff_of_le {k j t : ℕ} (ht : k - 2 ≤ t) : (cof k j).coeff t = 0 := by
  simp only [cof, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq, if_neg (by simpa using ht)]

lemma q_mul_coeff_zero (k j : ℕ) (P : ℝ[X]) : (q k j * P).coeff 0 = P.coeff 0 := by
  simp [q, mul_coeff_zero]

lemma q_mul_coeff_one (k j : ℕ) (P : ℝ[X]) :
    (q k j * P).coeff 1 = P.coeff 1 - eta k j * P.coeff 0 := by
  rw [q, show (X ^ 2 - C (eta k j) * X + 1) * P = X ^ 2 * P - C (eta k j) * (X * P) + P by ring,
    coeff_add, coeff_sub, coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul]
  simp [coeff_X_pow_mul']; ring

lemma q_mul_coeff_add_two (k j t : ℕ) (P : ℝ[X]) :
    (q k j * P).coeff (t + 2) = P.coeff (t + 2) - eta k j * P.coeff (t + 1) + P.coeff t := by
  rw [q, show (X ^ 2 - C (eta k j) * X + 1) * P = X ^ 2 * P - C (eta k j) * (X * P) + P by ring,
    coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul, show t + 2 = (t + 1) + 1 from rfl, coeff_X_mul]
  ring

/-- `q_j` divides `1 + x + … + x^(k-1)`, with the explicit quotient `cof k j`. -/
lemma q_mul_cof {k j : ℕ} (hk : 3 ≤ k) (hs : Real.sin (j * Real.pi / k) ≠ 0)
    (hc : Real.cos (j * Real.pi / k) ≠ 0) : q k j * cof k j = geom k := by
  have hs2 : Real.sin (2 * (j * Real.pi / k)) ≠ 0 := by
    rw [Real.sin_two_mul]; positivity
  have h1 : ∀ t, d k j (t + 2) - eta k j * d k j (t + 1) + d k j t = 1 := fun t => by
    simp only [d, eta]
    set a := (j : ℝ) * Real.pi / k
    rw [show (2 * ((t + 2 : ℕ) : ℝ) + 3) * a = (2 * ((t + 1 : ℕ) : ℝ) + 3) * a + 2 * a by push_cast; ring,
      show (2 * (t : ℝ) + 3) * a = (2 * ((t + 1 : ℕ) : ℝ) + 3) * a - 2 * a by push_cast; ring,
      Real.cos_add, Real.cos_sub]
    field_simp
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (-4 * Real.cos a) * Real.sin_sq_add_cos_sq a
  have h0 : d k j 0 = 1 := by
    simp only [d]
    set a := (j : ℝ) * Real.pi / k
    rw [div_eq_one_iff_eq (by positivity)]
    rw [show (2 * ((0 : ℕ) : ℝ) + 3) * a = 3 * a by push_cast; ring, Real.cos_three_mul, Real.sin_two_mul]
    linear_combination (-4 * Real.cos a) * Real.sin_sq_add_cos_sq a
  have h01 : d k j 1 - eta k j * d k j 0 = 1 := by
    rw [h0]
    simp only [d, eta]
    set a := (j : ℝ) * Real.pi / k
    rw [show (2 * ((1 : ℕ) : ℝ) + 3) * a = 3 * a + 2 * a by push_cast; ring, Real.cos_add, Real.cos_three_mul,
      Real.sin_two_mul, Real.cos_two_mul, Real.sin_three_mul]
    field_simp
    have := Real.sin_sq_add_cos_sq a
    have e : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by linarith
    ring_nf
    rw [show Real.sin a ^ 4 = (Real.sin a ^ 2) ^ 2 by ring, e]
    ring
  ext t
  rw [geom_coeff]
  rcases t with _ | _ | t
  · rw [q_mul_coeff_zero, cof_coeff (by omega) (by omega), h0, if_pos (by omega)]
  · rw [zero_add, q_mul_coeff_one, cof_coeff (by omega) (by omega), cof_coeff (by omega) (by omega), h01,
      if_pos (by omega)]
  · rw [show t + 1 + 1 = t + 2 from rfl, q_mul_coeff_add_two]
    split_ifs with h
    · rw [cof_coeff (by omega) (by omega), cof_coeff (by omega) (by omega),
        cof_coeff (by omega) (by omega), h1]
    · rw [cof_coeff_of_le (by omega), cof_coeff_of_le (by omega), cof_coeff_of_le (by omega)]
      ring

/-- The coefficients of `q_i · (C / q_j)`, where `C = 1 + x + … + x^(k-1)`. -/
lemma swap_coeff {k i j : ℕ} (hk : 3 ≤ k) (hs : Real.sin (j * Real.pi / k) ≠ 0)
    (hc : Real.cos (j * Real.pi / k) ≠ 0) (t : ℕ) :
    (q k i * cof k j).coeff (t + 1) =
      (if t + 1 < k then 1 else 0) + (eta k j - eta k i) * (cof k j).coeff t := by
  have : q k i * cof k j = geom k + C (eta k j - eta k i) * (X * cof k j) := by
    rw [← q_mul_cof hk hs hc, q, q, C_sub]; ring
  rw [this, coeff_add, coeff_C_mul, coeff_X_mul, geom_coeff]

/-- Lemma 1: the smallest coefficients. -/
lemma swap_pos_aux {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hu : -1 ≤ u) (hu1 : u ≤ 1) :
    (a ^ 2 ≤ b → 0 ≤ 1 + (b ^ 2 - a ^ 2) * (b - u) / ((1 - b ^ 2) * b)) ∧
    (a ^ 2 < b → 0 < 1 + (b ^ 2 - a ^ 2) * (b - u) / ((1 - b ^ 2) * b)) := by
  have hD : 0 < (1 - b ^ 2) * b := mul_pos (by nlinarith) hb
  have e : 1 + (b ^ 2 - a ^ 2) * (b - u) / ((1 - b ^ 2) * b) =
      ((1 - u) / 2 * ((1 + b) * (b - a ^ 2)) + (1 + u) / 2 * ((1 - b) * (b + a ^ 2))) /
        ((1 - b ^ 2) * b) := by
    rw [eq_div_iff hD.ne', add_mul, div_mul_cancel₀ _ hD.ne']; ring
  have hB : 0 < (1 - b) * (b + a ^ 2) := mul_pos (by linarith) (by positivity)
  rw [e]
  constructor <;> intro h
  · refine div_nonneg (add_nonneg (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
      (mul_nonneg (by linarith) hB.le)) hD.le
  · have hA : 0 < (1 + b) * (b - a ^ 2) := mul_pos (by linarith) (by linarith)
    refine div_pos ?_ hD
    rcases le_or_gt u 0 with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hA) (mul_nonneg (by linarith) hB.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hA.le) (mul_pos (by linarith) hB)

/-- Lemma 1 for the dice: if `cos²(iπ/k) ≤ cos(jπ/k)`, then `C q_i / q_j` is a possible loaded die. -/
lemma swap_loaded {k i j : ℕ} (hk : 3 ≤ k)
    (hci : 0 < Real.cos (i * Real.pi / k)) (hcj : 0 < Real.cos (j * Real.pi / k))
    (hcj1 : Real.cos (j * Real.pi / k) < 1) (hs : Real.sin (j * Real.pi / k) ≠ 0)
    (hne : Real.cos (i * Real.pi / k) ≠ Real.cos (j * Real.pi / k)) :
    (Real.cos (i * Real.pi / k) ^ 2 ≤ Real.cos (j * Real.pi / k) → Loaded k (q k i * cof k j)) ∧
    (Real.cos (i * Real.pi / k) ^ 2 < Real.cos (j * Real.pi / k) → Positive k (q k i * cof k j)) := by
  have he : eta k j - eta k i =
      4 * (Real.cos (j * Real.pi / k) ^ 2 - Real.cos (i * Real.pi / k) ^ 2) := by
    rw [eta, eta, Real.cos_two_mul, Real.cos_two_mul]; ring
  have hz : (cof k j).coeff 0 = 1 := by
    rw [← q_mul_coeff_zero k j, q_mul_cof hk hs hcj.ne', geom_coeff, if_pos (by omega)]
  have h0 : (q k i * cof k j).coeff 0 = 1 := by rw [q_mul_coeff_zero, hz]
  have hd : ∀ t, k ≤ t → (q k i * cof k j).coeff t = 0 := fun t ht => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
    rw [swap_coeff hk hs hcj.ne', if_neg (by omega), cof_coeff_of_le (by omega)]; ring
  have hco : ∀ t, t + 1 < k → (q k i * cof k j).coeff (t + 1) =
      1 + (Real.cos (j * Real.pi / k) ^ 2 - Real.cos (i * Real.pi / k) ^ 2) *
        (Real.cos (j * Real.pi / k) - Real.cos ((2 * t + 3) * (j * Real.pi / k))) /
          ((1 - Real.cos (j * Real.pi / k) ^ 2) * Real.cos (j * Real.pi / k)) := fun t ht => by
    rw [swap_coeff hk hs hcj.ne', if_pos ht, cof_coeff (by omega) (by omega), he, d,
      Real.sin_two_mul, ← Real.sin_sq]
    have := hcj.ne'
    field_simp
    ring
  have h1 : (q k i * cof k j).coeff 0 ≠ (q k i * cof k j).coeff 1 := by
    rw [h0, show (1 : ℕ) = 0 + 1 from rfl, swap_coeff hk hs hcj.ne', if_pos (by omega), hz, he]
    intro h
    have h2 : Real.cos (i * Real.pi / k) ^ 2 = Real.cos (j * Real.pi / k) ^ 2 := by linarith
    exact hne ((sq_eq_sq₀ hci.le hcj.le).1 h2)
  have key := fun t : ℕ => swap_pos_aux hci hcj hcj1
    (Real.neg_one_le_cos ((2 * t + 3) * (j * Real.pi / k)))
    (Real.cos_le_one ((2 * t + 3) * (j * Real.pi / k)))
  have A : Real.cos (i * Real.pi / k) ^ 2 ≤ Real.cos (j * Real.pi / k) → Loaded k (q k i * cof k j) := by
    refine fun h => ⟨hd, fun t => ?_, h1⟩
    rcases t with _ | t
    · rw [h0]; norm_num
    · rcases lt_or_ge (t + 1) k with ht | ht
      · rw [hco t ht]; exact (key t).1 h
      · rw [hd _ ht]
  refine ⟨A, fun h => ⟨A h.le, fun t ht => ?_⟩⟩
  rcases t with _ | t
  · rw [h0]; norm_num
  · rw [hco t ht]; exact (key t).2 h

/-! ## Twelve and more sides -/

lemma cos_facts {x : ℝ} (h0 : 0 < x) (h1 : x ≤ Real.pi / 12) :
    Real.cos (3 * x) ^ 2 ≤ Real.cos (4 * x) ∧ (x < Real.pi / 12 → Real.cos (3 * x) ^ 2 < Real.cos (4 * x)) ∧
    Real.cos (4 * x) ^ 2 < Real.cos (5 * x) := by
  have hpi := Real.pi_pos
  have e3 : Real.cos (4 * x) - Real.cos (3 * x) ^ 2 =
      (1 - Real.cos (2 * x)) * (4 * Real.cos (2 * x) ^ 2 - 3) / 2 := by
    rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul (2 * x), Real.cos_sq (3 * x),
      show 2 * (3 * x) = 3 * (2 * x) by ring, Real.cos_three_mul]; ring
  have h2 : Real.cos (2 * x) < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have s3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, fun h => ?_, ?_⟩
  · have : √3 / 2 ≤ Real.cos (2 * x) := by
      rw [← Real.cos_pi_div_six]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have : (√3 / 2) ^ 2 ≤ Real.cos (2 * x) ^ 2 := by gcongr
    nlinarith
  · have : √3 / 2 < Real.cos (2 * x) := by
      rw [← Real.cos_pi_div_six]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have : (√3 / 2) ^ 2 < Real.cos (2 * x) ^ 2 := by gcongr
    nlinarith
  · have hx : x < 0.262 := by have := Real.pi_lt_d4; linarith
    have hc : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
    have hc1 : Real.cos x < 1 := by
      rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
    obtain ⟨s, hs⟩ : ∃ s, Real.cos x = 1 - s := ⟨1 - Real.cos x, by ring⟩
    have hs0 : 0 < s := by linarith
    have hs1 : s < 0.0344 := by nlinarith
    have e4 : Real.cos (4 * x) = 2 * (2 * Real.cos x ^ 2 - 1) ^ 2 - 1 := by
      rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul, Real.cos_two_mul]
    have e5 : Real.cos (5 * x) = 16 * Real.cos x ^ 5 - 20 * Real.cos x ^ 3 + 5 * Real.cos x := by
      rw [show 5 * x = 3 * x + 2 * x by ring, Real.cos_add, Real.cos_three_mul, Real.cos_two_mul,
        Real.sin_three_mul, Real.sin_two_mul]
      have e : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
      ring_nf
      rw [show Real.sin x ^ 4 = (Real.sin x ^ 2) ^ 2 by ring, e]; ring
    rw [e4, e5, hs]
    have p2 : 236 * s - 1204 * s ^ 2 ≤ 6.7 := by nlinarith
    have p3 : s ^ 3 ≤ 0.0344 ^ 3 := by gcongr
    have p5 : s ^ 5 ≤ 0.0344 ^ 5 := by gcongr
    have p7 : s ^ 7 ≤ 0.0344 ^ 7 := by gcongr
    have p4 : 0 ≤ s ^ 4 := by positivity
    have p6 : 0 ≤ s ^ 6 := by positivity
    have p : 0 < 7 - 236 * s + 1204 * s ^ 2 - 2560 * s ^ 3 + 2800 * s ^ 4 - 1664 * s ^ 5 + 512 * s ^ 6 -
        64 * s ^ 7 := by norm_num at p3 p5 p7; linarith
    nlinarith [mul_pos hs0 p]

lemma swaps {k : ℕ} (hk : 12 ≤ k) :
    Loaded k (q k 3 * cof k 4) ∧ (13 ≤ k → Positive k (q k 3 * cof k 4)) ∧
    Positive k (q k 4 * cof k 3) ∧ Positive k (q k 4 * cof k 5) ∧ Positive k (q k 5 * cof k 4) ∧
    Positive k (q k 5 * cof k 3) ∧
    (∀ j, 1 ≤ j → j ≤ 5 → q k j * cof k j = geom k) := by
  have hpi := Real.pi_pos
  have hk' : (12 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hx0 : 0 < Real.pi / k := by positivity
  have hx1 : Real.pi / k ≤ Real.pi / 12 := by gcongr
  have ang : ∀ j : ℕ, (j : ℝ) * Real.pi / k = j * (Real.pi / k) := fun j => by ring
  have hb : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → 0 < (j : ℝ) * Real.pi / k ∧ (j : ℝ) * Real.pi / k < Real.pi / 2 := by
    intro j h1 h5
    have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
    have h5' : (j : ℝ) ≤ 5 := by exact_mod_cast h5
    rw [ang]
    constructor
    · positivity
    · nlinarith
  have hcp : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → 0 < Real.cos (j * Real.pi / k) := fun j h1 h5 =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hb j h1 h5).1], (hb j h1 h5).2⟩
  have hsp : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → Real.sin (j * Real.pi / k) ≠ 0 := fun j h1 h5 =>
    (Real.sin_pos_of_pos_of_lt_pi (hb j h1 h5).1 (by linarith [(hb j h1 h5).2])).ne'
  have hanti : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 5 →
      Real.cos (j * Real.pi / k) < Real.cos (i * Real.pi / k) := fun i j h1 hij h5 => by
    have : (i : ℝ) < j := by exact_mod_cast hij
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (hb i h1 (by omega)).1.le
      (by linarith [(hb j (by omega) h5).2]) ?_
    rw [ang, ang]; gcongr
  have hc1 : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → Real.cos (j * Real.pi / k) < 1 := fun j h1 h5 => by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [(hb j h1 h5).2]) (hb j h1 h5).1
  have down : ∀ i j : ℕ, 1 ≤ j → j < i → i ≤ 5 → Positive k (q k i * cof k j) := fun i j h1 hij h5 => by
    refine (swap_loaded (by omega) (hcp i (by omega) h5) (hcp j h1 (by omega)) (hc1 j h1 (by omega))
      (hsp j h1 (by omega)) (hanti j i h1 hij h5).ne).2 ?_
    have a := hanti j i h1 hij h5
    have b := hcp i (by omega) h5
    have c := hc1 i (by omega) h5
    nlinarith
  obtain ⟨f1, f2, f3⟩ := cos_facts hx0 hx1
  have s34 := swap_loaded (k := k) (i := 3) (j := 4) (by omega) (hcp 3 (by omega) (by omega))
    (hcp 4 (by omega) (by omega)) (hc1 4 (by omega) (by omega)) (hsp 4 (by omega) (by omega))
    (hanti 3 4 (by omega) (by omega) (by omega)).ne'
  have s45 := swap_loaded (k := k) (i := 4) (j := 5) (by omega) (hcp 4 (by omega) (by omega))
    (hcp 5 (by omega) (by omega)) (hc1 5 (by omega) (by omega)) (hsp 5 (by omega) (by omega))
    (hanti 4 5 (by omega) (by omega) (by omega)).ne'
  simp only [ang] at s34 s45
  push_cast at s34 s45
  refine ⟨s34.1 f1, fun h => s34.2 (f2 ?_), down 4 3 (by omega) (by omega) (by omega), s45.2 f3,
    down 5 4 (by omega) (by omega) (by omega), down 5 3 (by omega) (by omega) (by omega),
    fun j h1 h5 => q_mul_cof (by omega) (hsp j h1 h5) (hcp j h1 h5).ne'⟩
  have : (13 : ℝ) ≤ k := by exact_mod_cast h
  gcongr
  linarith

lemma pair {k i j : ℕ} {Q : ℝ[X] → Prop} (hi : q k i * cof k i = geom k) (hj : q k j * cof k j = geom k)
    (h1 : Q (q k i * cof k j)) (h2 : Q (q k j * cof k i)) : FairProduct k Q 2 := by
  refine ⟨![q k i * cof k j, q k j * cof k i], fun a => ?_, ?_⟩
  · fin_cases a
    · exact h1
    · exact h2
  · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sq]; nth_rewrite 1 [← hi]; rw [← hj]; ring

lemma triple {k a b c : ℕ} {Q : ℝ[X] → Prop} (ha : q k a * cof k a = geom k)
    (hb : q k b * cof k b = geom k) (hc : q k c * cof k c = geom k)
    (h1 : Q (q k a * cof k b)) (h2 : Q (q k b * cof k c)) (h3 : Q (q k c * cof k a)) : FairProduct k Q 3 := by
  refine ⟨![q k a * cof k b, q k b * cof k c, q k c * cof k a], fun a => ?_, ?_⟩
  · fin_cases a
    · exact h1
    · exact h2
    · exact h3
  · simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    calc _ = (q k a * cof k a) * (q k b * cof k b) * (q k c * cof k c) := by ring
      _ = _ := by rw [ha, hb, hc]; ring

/-- Existence for `k ≥ 12` and every `r ≥ 2`, with pairs and triples. -/
theorem loaded_of_twelve_le {k r : ℕ} (hk : 12 ≤ k) (hr : 2 ≤ r) : FairProduct k (Loaded k) r := by
  obtain ⟨s34, -, s43, s45, -, s53, hq⟩ := swaps hk
  exact (pair (hq 3 (by omega) (by omega)) (hq 4 (by omega) (by omega)) s34 s43.1).all
    (triple (hq 3 (by omega) (by omega)) (hq 4 (by omega) (by omega)) (hq 5 (by omega) (by omega))
      s34 s45.1 s53.1) hr

theorem positive_of_thirteen_le {k r : ℕ} (hk : 13 ≤ k) (hr : 2 ≤ r) : FairProduct k (Positive k) r := by
  obtain ⟨-, s34, s43, s45, -, s53, hq⟩ := swaps (show 12 ≤ k by omega)
  exact (pair (hq 3 (by omega) (by omega)) (hq 4 (by omega) (by omega)) (s34 hk) s43).all
    (triple (hq 3 (by omega) (by omega)) (hq 4 (by omega) (by omega)) (hq 5 (by omega) (by omega))
      (s34 hk) s45 s53) hr

theorem positive_twelve {r : ℕ} (hr : Even r) : FairProduct 12 (Positive 12) r := by
  obtain ⟨-, -, -, s45, s54, -, hq⟩ := swaps le_rfl
  exact (pair (hq 4 (by omega) (by omega)) (hq 5 (by omega) (by omega)) s45 s54).even hr

/-! ## Ten sides -/

theorem loaded_ten {r : ℕ} (hr : Even r) : FairProduct 10 (Loaded 10) r := by
  refine FairProduct.even ?_ hr
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg _
  have h3 : √5 < 3 := by nlinarith
  set f : ℝ := (1 + √5) / 2 with hf
  have hf2 : f ^ 2 = f + 1 := by rw [hf]; nlinarith
  have hf0 : 0 < f := by positivity
  have hfu : f < 2 := by linarith
  let A : ℝ[X] := 1 + C f * X ^ 2 + X ^ 4 + X ^ 5 + C f * X ^ 7 + X ^ 9
  let B : ℝ[X] := C 1 + C 2 * X + C (3 - f) * X ^ 2 + C (4 - 2 * f) * X ^ 3 + C (5 - 2 * f) * X ^ 4 +
    C (5 - 2 * f) * X ^ 5 + C (4 - 2 * f) * X ^ 6 + C (3 - f) * X ^ 7 + C 2 * X ^ 8 + C 1 * X ^ 9
  have hA : Loaded 10 A := by
    refine ⟨fun t ht => ?_, fun t => ?_, ?_⟩
    · simp only [A, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one]
      simp [show t ≠ 0 by omega, show t ≠ 2 by omega, show t ≠ 4 by omega,
        show t ≠ 5 by omega, show t ≠ 7 by omega, show t ≠ 9 by omega]
    · simp only [A, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one]
      positivity
    · simp [A, coeff_one]
  have hB : Loaded 10 B := by
    refine ⟨fun t ht => ?_, fun t => ?_, ?_⟩
    · simp only [B, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
      simp [show t ≠ 0 by omega, show t ≠ 2 by omega, show t ≠ 4 by omega, show 1 ≠ t by omega,
        show t ≠ 5 by omega, show t ≠ 7 by omega, show t ≠ 9 by omega, show t ≠ 3 by omega,
        show t ≠ 6 by omega, show t ≠ 8 by omega]
    · have a1 : 0 ≤ 3 - f := by linarith
      have a2 : 0 ≤ 4 - 2 * f := by linarith
      have a3 : 0 ≤ 5 - 2 * f := by linarith
      simp only [B, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
      positivity
    · simp only [B, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
      norm_num
  refine ⟨![A, B], fun a => ?_, ?_⟩
  · fin_cases a
    · exact hA
    · exact hB
  · have hC : (C f : ℝ[X]) ^ 2 = C f + 1 := by rw [← C_pow, hf2, C_add, C_1]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, A, B, geom,
      sum_range_succ, sum_range_zero, C_sub, C_mul, C_1]
    simp only [show (C 2 : ℝ[X]) = 2 from rfl, show (C 3 : ℝ[X]) = 3 from rfl,
      show (C 4 : ℝ[X]) = 4 from rfl, show (C 5 : ℝ[X]) = 5 from rfl]
    linear_combination ((X ^ 2 + X ^ 7) * (-X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - 2 * X ^ 5 - 2 * X ^ 6 - X ^ 7)) * hC

/-! ## Dealing out the factors -/

/-- Unique factorisation: if the product of the `P i` is `(∏ Q_j)^r` with different monic irreducible
`Q_j`, then every `P i` is a constant times a product of powers of the `Q_j`. -/
lemma exponents_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : ι → ℝ[X]) (hm : ∀ j, (Q j).Monic)
    (hi : ∀ j, Irreducible (Q j)) (hinj : Function.Injective Q) {r : ℕ} (P : Fin r → ℝ[X])
    (hP : ∏ i, P i = (∏ j, Q j) ^ r) :
    ∃ (c : Fin r → ℝ) (m : Fin r → ι → ℕ), (∀ j, ∑ i, m i j = r) ∧ (∀ i, c i ≠ 0) ∧
      ∀ i, P i = C (c i) * ∏ j, Q j ^ m i j := by
  classical
  let N : ℝ[X] → Multiset ℝ[X] := UniqueFactorizationMonoid.normalizedFactors
  have hne : ∀ i, P i ≠ 0 := fun i h => by
    have : (∏ j, Q j) ^ r ≠ 0 := pow_ne_zero _ (prod_ne_zero_iff.2 fun j _ => (hm j).ne_zero)
    exact this (hP ▸ prod_eq_zero (mem_univ i) h)
  have hN : ∀ s : Finset (Fin r), N (∏ i ∈ s, P i) = ∑ i ∈ s, N (P i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [N]
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, ← ih]
      exact UniqueFactorizationMonoid.normalizedFactors_mul (hne a) (prod_ne_zero_iff.2 fun j _ => hne j)
  have hQ : N (∏ j, Q j) = univ.val.map Q := by
    rw [Finset.prod_eq_multiset_prod]
    refine (UniqueFactorizationMonoid.normalizedFactors_prod_eq _ ?_).trans ?_
    · intro a ha
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 ha
      exact hi j
    · rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun j _ => (hm j).normalize_eq_self
  have hsum : ∑ i, N (P i) = r • univ.val.map Q := by
    rw [← hN, hP, ← hQ]; exact UniqueFactorizationMonoid.normalizedFactors_pow r
  have hsub : ∀ i, (N (P i)).toFinset ⊆ univ.image Q := fun i a ha => by
    have h1 : a ∈ ∑ i, N (P i) := Multiset.mem_sum.2 ⟨i, mem_univ i, Multiset.mem_toFinset.1 ha⟩
    rw [hsum] at h1
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul h1)
    exact mem_image_of_mem _ (mem_univ j)
  have hu : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ P i = C c * (N (P i)).prod := fun i => by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors (hne i)
    obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
    exact ⟨c, hc.ne_zero, by rw [hcu, mul_comm]; exact hu.symm⟩
  choose c hc hcP using hu
  refine ⟨c, fun i j => (N (P i)).count (Q j), fun j => ?_, hc, fun i => ?_⟩
  · rw [← Multiset.count_sum', hsum, Multiset.count_nsmul,
      Multiset.count_map_eq_count' _ _ hinj, Multiset.count_univ, mul_one]
  · conv_lhs => rw [hcP i, prod_multiset_count_of_subset _ _ (hsub i), prod_image fun a _ b _ h => hinj h]

lemma angle {k j : ℕ} (hj : 1 ≤ j) (h : 2 * j < k) :
    0 < (j : ℝ) * Real.pi / k ∧ (j : ℝ) * Real.pi / k < Real.pi / 2 := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h2 : 2 * (j : ℝ) < k := by exact_mod_cast h
  have hk : (0 : ℝ) < k := by linarith
  have := Real.pi_pos
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hk]
  nlinarith

lemma sin_ne {k j : ℕ} (hj : 1 ≤ j) (h : 2 * j < k) : Real.sin (j * Real.pi / k) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (angle hj h).1 (by linarith [(angle hj h).2, Real.pi_pos])).ne'

lemma cos_ne {k j : ℕ} (hj : 1 ≤ j) (h : 2 * j < k) : Real.cos (j * Real.pi / k) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [(angle hj h).1, Real.pi_pos], (angle hj h).2⟩).ne'

lemma q_monic (k j : ℕ) : (q k j).Monic := by rw [q]; monicity!

lemma q_natDegree (k j : ℕ) : (q k j).natDegree = 2 := by rw [q]; compute_degree!

lemma q_irreducible {k j : ℕ} (hj : 1 ≤ j) (h : 2 * j < k) : Irreducible (q k j) := by
  rw [(q_monic k j).irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [q_natDegree])
    (by rw [q_natDegree]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have hx : (q k j).eval x = 0 := (mem_roots'.1 hx).2
  have hs := Real.sin_pos_of_pos_of_lt_pi (x := 2 * (j * Real.pi / k)) (by linarith [(angle hj h).1])
    (by linarith [(angle hj h).2])
  have e := Real.sin_sq_add_cos_sq (2 * (j * Real.pi / k))
  simp only [q, eta, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one] at hx
  nlinarith [sq_nonneg (x - Real.cos (2 * (j * Real.pi / k)))]

lemma eta_inj {k i j : ℕ} (hi : 1 ≤ i) (hi' : 2 * i < k) (hj : 1 ≤ j) (hj' : 2 * j < k)
    (h : eta k i = eta k j) : i = j := by
  have h1 := angle hi hi'
  have h2 := angle hj hj'
  have h3 := Real.injOn_cos (x₁ := 2 * (i * Real.pi / k)) (x₂ := 2 * (j * Real.pi / k))
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by unfold eta at h; linarith)
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp := Real.pi_pos
  field_simp at h3
  exact_mod_cast h3

lemma geom_mul (k : ℕ) : geom k * (X - 1) = X ^ k - 1 := by rw [geom]; exact geom_sum_mul X k

lemma geom_monic {k : ℕ} (hk : 1 ≤ k) : (geom k).Monic :=
  monic_geom_sum_X (by omega)

lemma geom_natDegree {k : ℕ} (hk : 1 ≤ k) : (geom k).natDegree = k - 1 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun t ht => ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [geom_coeff, if_neg (by omega)]
  · rw [geom_coeff, if_pos (by omega)]; exact one_ne_zero

/-- The factors of `1 + x + … + x^(k-1)`: `e` times `1 + x`, and `q_1, …, q_n`. -/
def factor (k n e : ℕ) : Fin e ⊕ Fin n → ℝ[X] := Sum.elim (fun _ => X + 1) fun j => q k (j + 1)

lemma factor_monic (k n e : ℕ) (a) : (factor k n e a).Monic := by
  rcases a with a | a
  · exact (monic_X_add_C (1 : ℝ))
  · exact q_monic _ _

lemma factor_irreducible {k n e : ℕ} (hk : k = 2 * n + 1 + e) (a) : Irreducible (factor k n e a) := by
  rcases a with a | a
  · exact irreducible_of_degree_eq_one (degree_X_add_C (1 : ℝ))
  · exact q_irreducible (by omega) (by omega)

lemma factor_injective {k n e : ℕ} (hk : k = 2 * n + 1 + e) (he : e ≤ 1) :
    Function.Injective (factor k n e) := by
  have key : ∀ j, (X + 1 : ℝ[X]) ≠ q k j := fun j h => by
    have := congrArg natDegree h
    rw [q_natDegree, show (X + 1 : ℝ[X]) = X + C 1 by simp, natDegree_X_add_C] at this
    omega
  rintro (a | a) (b | b) h
  · congr 1; ext; omega
  · exact absurd h (key _)
  · exact absurd h.symm (key _)
  · have h1 : (q k (a + 1)).coeff 1 = (q k (b + 1)).coeff 1 := congrArg (fun P => coeff P 1) h
    have h2 : ∀ j, (q k j).coeff 1 = -eta k j := fun j => by
      have := q_mul_coeff_one k j 1
      simpa [coeff_one] using this
    rw [h2, h2, neg_inj] at h1
    have := eta_inj (by omega) (by omega) (by omega) (by omega) h1
    congr 1; ext; omega

/-- The factorisation of `1 + x + … + x^(k-1)`. -/
theorem geom_eq_prod {k n e : ℕ} (hk : k = 2 * n + 1 + e) (he : e ≤ 1) :
    geom k = ∏ a, factor k n e a := by
  have hdvd : ∏ a, factor k n e a ∣ geom k := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) fun a _ => ?_
    · refine (dvd_or_isCoprime _ (factor k n e b) (factor_irreducible hk a)).resolve_left fun h => hab ?_
      exact factor_injective hk he (eq_of_monic_of_associated (factor_monic k n e a) (factor_monic k n e b)
        ((factor_irreducible hk a).associated_of_dvd (factor_irreducible hk b) h))
    · rcases a with a | a
      · have h1 : (geom k).eval (-1) = 0 := by
          have h2 := congrArg (eval (-1)) (geom_mul k)
          have := a.2
          have h3 : Even k := ⟨n + 1, by omega⟩
          simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow, h3.neg_one_pow] at h2
          linarith
        have := dvd_iff_isRoot.2 h1
        simpa [factor] using this
      · have := a.2
        exact ⟨_, (q_mul_cof (by omega) (sin_ne (by omega) (by omega)) (cos_ne (by omega) (by omega))).symm⟩
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun a _ => factor_monic k n e a)
    (geom_monic (by omega)) hdvd ?_
  rw [geom_natDegree (by omega), natDegree_prod_of_monic _ _ fun a _ => factor_monic k n e a,
    Fintype.sum_sum_type]
  simp only [factor, Sum.elim_inl, Sum.elim_inr, q_natDegree,
    show (X + 1 : ℝ[X]).natDegree = 1 from natDegree_X_add_C (1 : ℝ), sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

/-- The polynomial with the exponents `m`. -/
def poly (k n e : ℕ) (m : Fin n → ℕ) : ℝ[X] := (∏ j : Fin n, q k (j + 1) ^ m j) * (X + 1) ^ e

/-- If `r` polynomials of degree less than `k` have the product `(1 + x + … + x^(k-1))^r`, then each of them
is a constant times a `poly k n e m` with `m_1 + … + m_n = n`, and for each `j` the exponents `m_j` of the `r`
polynomials add up to `r`. -/
theorem exponents {k n e r : ℕ} (hk : k = 2 * n + 1 + e) (he : e ≤ 1) (P : Fin r → ℝ[X])
    (hd : ∀ i t, k ≤ t → (P i).coeff t = 0) (hP : ∏ i, P i = geom k ^ r) :
    ∃ (c : Fin r → ℝ) (m : Fin r → Fin n → ℕ), (∀ j, ∑ i, m i j = r) ∧ (∀ i, ∑ j, m i j = n) ∧
      (∀ i, c i ≠ 0) ∧ ∀ i, P i = C (c i) * poly k n e (m i) := by
  obtain ⟨c, m, hm, hc, hcm⟩ := exponents_aux (factor k n e) (factor_monic k n e) (factor_irreducible hk)
    (factor_injective hk he) P (by rw [hP, geom_eq_prod hk he])
  have hne : ∀ i, P i ≠ 0 := fun i => by
    rw [hcm i]
    exact mul_ne_zero (C_ne_zero.2 (hc i)) (prod_ne_zero_iff.2 fun a _ =>
      pow_ne_zero _ (factor_monic k n e a).ne_zero)
  have hdeg : ∀ i, (P i).natDegree = k - 1 := by
    have h1 : ∀ i ∈ univ, (P i).natDegree ≤ k - 1 := fun i _ =>
      natDegree_le_iff_coeff_eq_zero.2 fun t ht => hd i t (by omega)
    have h2 : ∑ i, (P i).natDegree = ∑ _i : Fin r, (k - 1) := by
      rw [← natDegree_prod _ _ fun i _ => hne i, hP, natDegree_pow, geom_natDegree (by omega)]; simp
    exact fun i => (sum_eq_sum_iff_of_le h1).1 h2 i (mem_univ i)
  have hdeg' : ∀ i, ∑ l, m i (Sum.inl l) + 2 * ∑ j, m i (Sum.inr j) = 2 * n + e := fun i => by
    have h1 := hdeg i
    rw [hcm i, natDegree_C_mul (hc i), natDegree_prod_of_monic _ _ fun a _ => (factor_monic k n e a).pow _,
      Fintype.sum_sum_type] at h1
    simp only [natDegree_pow, factor, Sum.elim_inl, Sum.elim_inr, q_natDegree,
      show (X + 1 : ℝ[X]).natDegree = 1 from natDegree_X_add_C (1 : ℝ), ← sum_mul] at h1
    omega
  have he1 : ∀ i, ∀ l, m i (Sum.inl l) = 1 := by
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · exact fun i l => l.elim0
    · have h1 : ∀ i ∈ (univ : Finset (Fin r)), 1 ≤ m i (Sum.inl 0) := fun i _ => by
        have := hdeg' i
        rw [Fin.sum_univ_one] at this
        omega
      have h2 : ∑ _i : Fin r, 1 = ∑ i, m i (Sum.inl 0) := by rw [hm]; simp
      intro i l
      rw [Fin.fin_one_eq_zero l]
      exact ((sum_eq_sum_iff_of_le h1).1 h2 i (mem_univ i)).symm
  refine ⟨c, fun i j => m i (Sum.inr j), fun j => hm _, fun i => ?_, hc, fun i => ?_⟩
  · have := hdeg' i
    change ∑ j, m i (Sum.inr j) = n
    simp only [he1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · rw [hcm i, Fintype.prod_sum_type, poly, mul_comm (∏ l, _)]
    simp [factor, he1]

/-! ## Lemma 3: the first factor never occurs twice -/

/-- `Σ a_t w_t` for the polynomial `Σ a_t x^t` -/
def pairing (w : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := lsum fun t => w t • LinearMap.id

lemma pairing_eq (w : ℕ → ℝ) {k : ℕ} {P : ℝ[X]} (hd : ∀ t, k ≤ t → P.coeff t = 0) :
    pairing w P = ∑ t ∈ range k, w t * P.coeff t := by
  rw [pairing, lsum_apply]
  rcases k with _ | k
  · rw [show P = 0 from ext fun t => by simpa using hd t (by omega)]; simp
  · refine sum_over_range' _ (by simp) _ (Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun t ht => hd t ht))

lemma pairing_q (w : ℕ → ℝ) (k j : ℕ) (P : ℝ[X]) :
    pairing w (q k j * P) = pairing (fun t => w (t + 2) - eta k j * w (t + 1) + w t) P := by
  have h0 : ∀ (w : ℕ → ℝ) t a, pairing w (C a * X ^ t) = w t * a := fun w t a => by
    rw [pairing, lsum_apply, C_mul_X_pow_eq_monomial, sum_monomial_index _ _ (by simp)]; simp
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, map_add, hP, hQ]
  | monomial t a =>
    rw [← C_mul_X_pow_eq_monomial, h0, q, show (X ^ 2 - C (eta k j) * X + 1) * (C a * X ^ t) =
      C a * X ^ (t + 2) - eta k j • (C a * X ^ (t + 1)) + C a * X ^ t by rw [smul_eq_C_mul]; ring,
      map_add, map_sub, map_smul, h0, h0, h0, smul_eq_mul]
    ring

lemma mul_sin_nonneg {x : ℝ} (h1 : -Real.pi < x) (h2 : x < Real.pi) :
    0 ≤ x * Real.sin x ∧ (x ≠ 0 → 0 < x * Real.sin x) := by
  rcases lt_trichotomy x 0 with h | h | h
  · have := mul_pos_of_neg_of_neg h (Real.sin_neg_of_neg_of_neg_pi_lt h h1)
    exact ⟨this.le, fun _ => this⟩
  · subst h; simp
  · have := mul_pos h (Real.sin_pos_of_pos_of_lt_pi h h2)
    exact ⟨this.le, fun _ => this⟩

/-- Lemma 3: a non-negative polynomial of degree less than `k` with `P(0) ≠ 0` is not divisible by `q_1²`. -/
theorem not_sq_dvd {k : ℕ} (hk : 2 ≤ k) {P : ℝ[X]} (hd : ∀ t, k ≤ t → P.coeff t = 0)
    (h0 : ∀ t, 0 ≤ P.coeff t) (h1 : P.coeff 0 ≠ 0) : ¬ q k 1 ^ 2 ∣ P := by
  rintro ⟨R, hR⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hpi := Real.pi_pos
  let y : ℕ → ℝ := fun t => (2 * t - (k - 1)) * (Real.pi / k)
  have hz : pairing (fun t => y t * Real.sin (y t)) P = 0 := by
    rw [hR, sq, mul_assoc, pairing_q, pairing_q]
    convert_to pairing (fun _ => (0 : ℝ)) R = 0
    · congr 2
      funext t
      set b := 2 * (Real.pi / k)
      have e1 : ∀ s : ℕ, y (t + s) = y t + s * b := fun s => by simp only [y, b]; push_cast; ring
      have e2 : eta k 1 = 2 * Real.cos b := by simp only [eta, b]; push_cast; ring_nf
      rw [show t + 2 + 2 = t + 4 by ring, show t + 2 + 1 = t + 3 by ring, show t + 1 + 2 = t + 3 by ring,
        show t + 1 + 1 = t + 2 by ring, e1, e1, e1, e1, e2]
      push_cast
      rw [show y t + 4 * b = (y t + 2 * b) + 2 * b by ring, show y t + 3 * b = (y t + 2 * b) + b by ring,
        show Real.sin (y t) = Real.sin ((y t + 2 * b) - 2 * b) by ring_nf,
        show Real.sin (y t + 1 * b) = Real.sin ((y t + 2 * b) - b) by ring_nf]
      simp only [Real.sin_add (y t + 2 * b), Real.sin_sub, Real.sin_two_mul b, Real.cos_two_mul b]
      ring
    · simp [pairing, lsum_apply, Polynomial.sum]
  rw [pairing_eq _ hd] at hz
  have hy : ∀ t < k, -Real.pi < y t ∧ y t < Real.pi := fun t ht => by
    have h2 : (t : ℝ) + 1 ≤ k := by exact_mod_cast ht
    have h3 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h4 : (k : ℝ) * (Real.pi / k) = Real.pi := by field_simp
    have h5 : 0 < Real.pi / k := by positivity
    simp only [y]
    constructor <;> nlinarith
  have hpos : 0 < ∑ t ∈ range k, y t * Real.sin (y t) * P.coeff t := by
    refine sum_pos' (fun t ht => ?_) ⟨0, mem_range.2 (by omega), ?_⟩
    · have := hy t (mem_range.1 ht)
      exact mul_nonneg (mul_sin_nonneg this.1 this.2).1 (h0 t)
    · have := hy 0 (by omega)
      refine mul_pos ((mul_sin_nonneg this.1 this.2).2 ?_) (lt_of_le_of_ne (h0 0) h1.symm)
      have h5 : 0 < Real.pi / k := by positivity
      simp only [y]
      refine mul_ne_zero ?_ h5.ne'
      push_cast; linarith
  exact hpos.ne' hz

/-! ## The first coefficients of a die -/

lemma poly_coeff_zero (k n e : ℕ) (m : Fin n → ℕ) : (poly k n e m).coeff 0 = 1 := by
  simp [poly, coeff_zero_eq_eval_zero, eval_prod, q]

lemma coeff_one_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (h : ∀ i ∈ s, (f i).coeff 0 = 1) :
    (∏ i ∈ s, f i).coeff 1 = ∑ i ∈ s, (f i).coeff 1 ∧ (∏ i ∈ s, f i).coeff 0 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    have h3 := h a (mem_insert_self a s)
    rw [prod_insert ha, sum_insert ha, mul_coeff_one, mul_coeff_zero, h1, h2, h3]
    constructor <;> ring

lemma q_coeff (k j : ℕ) : (q k j).coeff 0 = 1 ∧ (q k j).coeff 1 = -eta k j := by
  constructor
  · simp [q]
  · simpa [coeff_one] using q_mul_coeff_one k j 1

lemma q_pow_coeff (k j m : ℕ) : (q k j ^ m).coeff 1 = -(m * eta k j) ∧ (q k j ^ m).coeff 0 = 1 := by
  have := coeff_one_prod (range m) (fun _ => q k j) fun _ _ => (q_coeff k j).1
  simpa [(q_coeff k j).2] using this

lemma poly_coeff_one (k n e : ℕ) (m : Fin n → ℕ) :
    (poly k n e m).coeff 1 = e - ∑ j : Fin n, m j * eta k (j + 1) := by
  have h := coeff_one_prod univ (fun j : Fin n => q k (j + 1) ^ m j) fun j _ => (q_pow_coeff _ _ _).2
  have h' : ((X + 1 : ℝ[X]) ^ e).coeff 1 = e ∧ ((X + 1 : ℝ[X]) ^ e).coeff 0 = 1 := by
    have := coeff_one_prod (range e) (fun _ => (X + 1 : ℝ[X])) fun _ _ => by simp
    simpa [coeff_one] using this
  rw [poly, mul_coeff_one, h.1, h.2, h'.1, h'.2]
  simp only [(q_pow_coeff _ _ _).1, sum_neg_distrib]
  ring

lemma poly_one {k n e : ℕ} (hk : k = 2 * n + 1 + e) (he : e ≤ 1) : poly k n e (fun _ => 1) = geom k := by
  rw [geom_eq_prod hk he, Fintype.prod_sum_type, poly, mul_comm]
  simp [factor]

/-- The sum of the `η_j`. -/
lemma sum_eta {k n e : ℕ} (hn : 1 ≤ n) (hk : k = 2 * n + 1 + e) (he : e ≤ 1) :
    ∑ j : Fin n, eta k (j + 1) = e - 1 := by
  have h := poly_coeff_one k n e fun _ => 1
  rw [poly_one hk he, geom_coeff, if_pos (by omega)] at h
  simp only [Nat.cast_one, one_mul] at h
  linarith

/-! ## Dice with the sum law of fair dice -/

/-- What follows for the dice from unique factorisation and Lemma 3. -/
theorem dice_exponents {k n e r : ℕ} (hk : k = 2 * n + 1 + e) (he : e ≤ 1) {p : Fin r → Fin k → ℝ}
    (hp : BehavesLikeFair p) :
    ∃ m : Fin r → Fin n → ℕ, (∀ j, ∑ i, m i j = r) ∧ (∀ i, ∑ j, m i j = n) ∧
      (∀ i t, 0 ≤ (poly k n e (m i)).coeff t) ∧
      (∀ i, (∀ t, 0 < p i t) → ∀ t < k, 0 < (poly k n e (m i)).coeff t) ∧
      (∀ i, (∀ j, m i j = 1) → p i = fair k) ∧
      (∀ i, ∀ j : Fin n, (j : ℕ) = 0 → m i j ≤ 1) := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1 := (law_iff p).1 hp.law
  have hP : ∏ i, (C (k : ℝ) * diePoly (p i)) = geom k ^ r := by
    rw [prod_mul_distrib, h1, mul_pow, ← mul_assoc]
    simp only [prod_const, card_univ, Fintype.card_fin]
    rw [← mul_pow, ← C_mul, mul_one_div_cancel hkp.ne', C_1, one_pow, one_mul]
  have hd : ∀ i t, k ≤ t → (C (k : ℝ) * diePoly (p i)).coeff t = 0 := fun i t ht => by
    rw [coeff_C_mul, diePoly_coeff_of_le _ ht, mul_zero]
  obtain ⟨c, m, hm, hm', hc, hcm⟩ := exponents hk he _ hd hP
  have hdc : ∀ i, ∀ t : Fin k, k * p i t = c i * (poly k n e (m i)).coeff t := fun i t => by
    have := congrArg (fun P => coeff P t) (hcm i)
    simpa only [coeff_C_mul, diePoly_coeff] using this
  have hcp : ∀ i, 0 < c i := fun i => by
    have h2 := hdc i ⟨0, by omega⟩
    rw [poly_coeff_zero, mul_one] at h2
    exact lt_of_le_of_ne (h2 ▸ mul_nonneg hkp.le ((hp.isDie i).nonneg _)) (hc i).symm
  have hz : ∀ i t, k ≤ t → (poly k n e (m i)).coeff t = 0 := fun i t ht => by
    have := hd i t ht
    rw [hcm i, coeff_C_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (hc i)
  have hnn : ∀ i t, 0 ≤ (poly k n e (m i)).coeff t := fun i t => by
    rcases lt_or_ge t k with ht | ht
    · exact nonneg_of_mul_nonneg_right (hdc i ⟨t, ht⟩ ▸ mul_nonneg hkp.le ((hp.isDie i).nonneg _)) (hcp i)
    · rw [hz i t ht]
  refine ⟨m, hm, hm', hnn, fun i h t ht => ?_, fun i h => ?_, fun i j hj => ?_⟩
  · exact pos_of_mul_pos_right (hdc i ⟨t, ht⟩ ▸ mul_pos hkp (h _)) (hcp i).le
  · have h2 : ∀ t, k * p i t = c i := fun t => by
      rw [hdc, show m i = fun _ => 1 from funext h, poly_one hk he, geom_coeff, if_pos t.2, mul_one]
    have h3 : ∑ t, (k : ℝ) * p i t = k * c i := by simp [h2]
    rw [← mul_sum, (hp.isDie i).sum_eq_one] at h3
    have h4 := mul_left_cancel₀ hkp.ne' h3
    funext t
    rw [fair, eq_div_iff hkp.ne', mul_comm, h2, ← h4]
  · by_contra h
    refine not_sq_dvd (k := k) (by omega) (hz i) (hnn i) (by rw [poly_coeff_zero]; exact one_ne_zero) ?_
    refine Dvd.dvd.mul_right (Dvd.dvd.trans ?_ (dvd_prod_of_mem _ (mem_univ j))) _
    rw [hj]
    exact pow_dvd_pow _ (by omega)

lemma all_one {r : ℕ} {f : Fin r → ℕ} (h : ∑ i, f i = r) (h1 : ∀ i, f i ≤ 1) (i : Fin r) : f i = 1 :=
  (sum_eq_sum_iff_of_le (s := univ) (g := fun _ => 1) fun i _ => h1 i).1 (by simp [h]) i (mem_univ i)

/-! ## Numbers -/

lemma cos_bounds {k : ℕ} {l u : ℝ} (hk : 4 ≤ k) (hl : l ≤ 1 - (3.1416 / k) ^ 2 / 2)
    (hu : 1 - (3.1415 / k) ^ 2 / 2 + (3.1416 / k) ^ 4 * (5 / 96) ≤ u) :
    l ≤ Real.cos (Real.pi / k) ∧ Real.cos (Real.pi / k) ≤ u := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have h1 : 3.1415 / k ≤ Real.pi / k := by gcongr; exact Real.pi_gt_d4.le
  have h2 : Real.pi / k ≤ 3.1416 / k := by gcongr; exact Real.pi_lt_d4.le
  have h3 : 0 < Real.pi / k := by positivity
  have h4 : Real.pi / k ≤ 1 := by rw [div_le_one hkp]; linarith [Real.pi_lt_d4]
  have h5 : (3.1415 / k : ℝ) ^ 2 ≤ (Real.pi / k) ^ 2 := by gcongr
  have h6 : (Real.pi / k) ^ 2 ≤ (3.1416 / k : ℝ) ^ 2 := by gcongr
  have h7 : (Real.pi / k) ^ 4 ≤ (3.1416 / k : ℝ) ^ 4 := by gcongr
  have h8 := abs_le.1 (Real.cos_bound (x := Real.pi / k) (by rwa [abs_of_pos h3]))
  rw [abs_of_pos h3] at h8
  have h9 : 1 - (Real.pi / k) ^ 2 / 2 ≤ Real.cos (Real.pi / k) := Real.one_sub_sq_div_two_le_cos
  constructor <;> linarith [h8.2]

lemma eta_one (k : ℕ) : eta k 1 = 4 * Real.cos (Real.pi / k) ^ 2 - 2 := by
  rw [eta, Real.cos_two_mul, Nat.cast_one, one_mul]; ring

lemma eta_double (k j : ℕ) : eta k (2 * j) = eta k j ^ 2 - 2 := by
  rw [eta, eta, show 2 * (((2 * j : ℕ) : ℝ) * Real.pi / k) = 2 * (2 * (j * Real.pi / k)) by push_cast; ring,
    Real.cos_two_mul]
  ring

lemma eta_last {k n : ℕ} (hk : k = 2 * n + 1) : eta k n = -2 * Real.cos (Real.pi / k) := by
  have : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [eta, show 2 * ((n : ℝ) * Real.pi / k) = Real.pi - Real.pi / k by
    field_simp; rw [hk]; push_cast; ring, Real.cos_pi_sub]
  ring

/-! ## Small dice: the tables -/

lemma seven {m : Fin 3 → ℕ} (hs : ∑ j, m j = 3) (h : ∀ t, 0 ≤ (poly 7 3 0 m).coeff t) (h0 : m 0 = 1) :
    m 1 ≤ 1 := by
  have a := h 1
  rw [poly_coeff_one] at a
  have b := cos_bounds (k := 7) (l := 0.899) (u := 0.902) (by norm_num) (by norm_num) (by norm_num)
  have e1 := eta_one 7
  have e2 := eta_double 7 1
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, h0] at a hs
  norm_num at a e1 e2 b
  by_contra hc
  obtain ⟨h1, h2⟩ : m 1 = 2 ∧ m 2 = 0 := by omega
  rw [h1, h2, e2] at a
  have : 1.23 ≤ eta 7 1 := by nlinarith
  push_cast at a
  nlinarith

lemma eight {m : Fin 3 → ℕ} (hs : ∑ j, m j = 3) (h : ∀ t, 0 ≤ (poly 8 3 1 m).coeff t) (h0 : m 0 = 1) :
    m 1 ≤ 1 := by
  have a := h 1
  rw [poly_coeff_one] at a
  have b := cos_bounds (k := 8) (l := 0.92) (u := 0.93) (by norm_num) (by norm_num) (by norm_num)
  have e1 := eta_one 8
  have e2 := eta_double 8 1
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, h0] at a hs
  norm_num at a e1 e2 b
  by_contra hc
  obtain ⟨h1, h2⟩ : m 1 = 2 ∧ m 2 = 0 := by omega
  rw [h1, h2, e2] at a
  have : 1.38 ≤ eta 8 1 := by nlinarith
  push_cast at a
  nlinarith

/-- The third coefficient of `C q_i / q_j`. -/
lemma third_coeff {k i j : ℕ} {F : ℝ[X]} (hk : 4 ≤ k) (h : q k j * F = q k i * geom k) :
    F.coeff 3 = 1 + (eta k j - eta k i) * (eta k j + eta k j ^ 2) := by
  have c := fun t => congrArg (fun P => coeff P t) h
  have c0 := c 0
  have c1 := c 1
  have c2 := c (0 + 2)
  have c3 := c (1 + 2)
  simp only [q_mul_coeff_zero, q_mul_coeff_one, q_mul_coeff_add_two, geom_coeff] at c0 c1 c2 c3
  simp only [show 0 < k by omega, show 1 < k by omega, show 0 + 2 < k by omega, show 1 + 2 < k by omega,
    if_true, zero_add] at c0 c1 c2 c3
  norm_num at c0 c1 c2 c3
  rw [c0] at c1 c2
  have f1 : F.coeff 1 = 1 + eta k j - eta k i := by linarith
  rw [f1] at c2 c3
  have f2 : F.coeff 2 = 1 - eta k i + eta k j * (1 + eta k j - eta k i) := by linarith
  rw [f2] at c3
  linarith

lemma eta_nine : 1.51 ≤ eta 9 1 ∧ eta 9 1 ≤ 1.54 ∧ eta 9 2 = eta 9 1 ^ 2 - 2 ∧ eta 9 3 = -1 ∧
    eta 9 4 = -eta 9 1 - eta 9 2 := by
  have b := cos_bounds (k := 9) (l := 0.939) (u := 0.94) (by norm_num) (by norm_num) (by norm_num)
  have e1 := eta_one 9
  have e2 := eta_double 9 1
  have e3 : eta 9 3 = -1 := by
    rw [eta, show 2 * (((3 : ℕ) : ℝ) * Real.pi / (9 : ℕ)) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have e4 := sum_eta (k := 9) (n := 4) (e := 0) (by norm_num) (by norm_num) (by norm_num)
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add] at e4
  norm_num at e1 e2 e4 b
  refine ⟨by nlinarith, by nlinarith, e2, e3, by linarith⟩

lemma nine_one {m : Fin 4 → ℕ} (hs : ∑ j, m j = 4) (h : ∀ t, 0 ≤ (poly 9 4 0 m).coeff t) (h0 : m 0 = 1) :
    m 1 ≤ 1 := by
  have a := h 1
  rw [poly_coeff_one] at a
  obtain ⟨b1, b2, e2, e3, e4⟩ := eta_nine
  have b3 : 0.28 ≤ eta 9 2 := by nlinarith
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, h0] at a hs
  norm_num at a
  rw [e3, e4] at a
  by_contra hc
  obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ : (m 1 = 2 ∧ m 2 = 0 ∧ m 3 = 1) ∨
    (m 1 = 2 ∧ m 2 = 1 ∧ m 3 = 0) ∨ (m 1 = 3 ∧ m 2 = 0 ∧ m 3 = 0) := by omega
  all_goals rw [h1, h2, h3] at a; push_cast at a; linarith

lemma nine_two {m : Fin 4 → ℕ} (hs : ∑ j, m j = 4) (h : ∀ t, 0 ≤ (poly 9 4 0 m).coeff t) (h0 : m 0 = 1)
    (h1 : m 1 = 1) : m 2 ≤ 1 := by
  by_contra hc
  simp only [Fin.sum_univ_four] at hs
  obtain ⟨h2, h3⟩ : m 2 = 2 ∧ m 3 = 0 := by omega
  have a := h 3
  have hF : q 9 4 * poly 9 4 0 m = q 9 3 * geom 9 := by
    rw [← poly_one (k := 9) (n := 4) (e := 0) (by norm_num) (by norm_num), poly, poly]
    simp only [Fin.prod_univ_four, h0, h1, h2, h3, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  rw [third_coeff (by norm_num) hF] at a
  obtain ⟨b1, b2, e2, e3, e4⟩ := eta_nine
  have b3 : 0.28 ≤ eta 9 2 := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y, eta 9 4 = -1 - y := ⟨-1 - eta 9 4, by ring⟩
  have hy1 : 0.79 ≤ y := by linarith
  rw [e3, hy] at a
  have : 0.62 ≤ y ^ 2 := by nlinarith
  nlinarith

lemma eta_ten : 1.6 < eta 10 1 ∧ eta 10 2 = eta 10 1 - 1 ∧ eta 10 3 = 1 - eta 10 1 ∧ eta 10 4 = -eta 10 1 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg _
  have e1 : eta 10 1 = (1 + √5) / 2 := by
    rw [eta, show 2 * (((1 : ℕ) : ℝ) * Real.pi / (10 : ℕ)) = Real.pi / 5 by push_cast; ring,
      Real.cos_pi_div_five]; ring
  have e2 := eta_double 10 1
  have e3 : eta 10 3 = -eta 10 2 := by
    rw [eta, eta, show 2 * (((3 : ℕ) : ℝ) * Real.pi / (10 : ℕ)) =
      Real.pi - 2 * (((2 : ℕ) : ℝ) * Real.pi / (10 : ℕ)) by push_cast; ring, Real.cos_pi_sub]; ring
  have e4 : eta 10 4 = -eta 10 1 := by
    rw [eta, eta, show 2 * (((4 : ℕ) : ℝ) * Real.pi / (10 : ℕ)) =
      Real.pi - 2 * (((1 : ℕ) : ℝ) * Real.pi / (10 : ℕ)) by push_cast; ring, Real.cos_pi_sub]; ring
  norm_num at e2
  have e2' : eta 10 2 = eta 10 1 - 1 := by rw [e2, e1]; nlinarith
  exact ⟨by rw [e1]; nlinarith, e2', by rw [e3, e2']; ring, e4⟩

lemma ten_one {m : Fin 4 → ℕ} (hs : ∑ j, m j = 4) (h : ∀ t, 0 ≤ (poly 10 4 1 m).coeff t) (h0 : m 0 = 1) :
    m 1 ≤ 1 := by
  have a := h 1
  rw [poly_coeff_one] at a
  obtain ⟨b1, e2, e3, e4⟩ := eta_ten
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, h0] at a hs
  norm_num at a
  rw [e2, e3, e4] at a
  by_contra hc
  obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ : (m 1 = 2 ∧ m 2 = 0 ∧ m 3 = 1) ∨
    (m 1 = 2 ∧ m 2 = 1 ∧ m 3 = 0) ∨ (m 1 = 3 ∧ m 2 = 0 ∧ m 3 = 0) := by omega
  all_goals rw [h1, h2, h3] at a; push_cast at a; linarith

/-- The die with the exponents `1, 1, 2, 0` for ten sides has a side with probability 0. -/
lemma ten_two_positive {m : Fin 4 → ℕ} (hs : ∑ j, m j = 4) (h : 0 < (poly 10 4 1 m).coeff 1)
    (h0 : m 0 = 1) (h1 : m 1 = 1) : m 2 ≤ 1 := by
  have a := h
  rw [poly_coeff_one] at a
  obtain ⟨b1, e2, e3, e4⟩ := eta_ten
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, h0, h1] at a hs
  norm_num at a
  rw [e2, e3, e4] at a
  by_contra hc
  obtain ⟨h2, h3⟩ : m 2 = 2 ∧ m 3 = 0 := by omega
  rw [h2, h3] at a; push_cast at a; linarith

lemma eta_eleven : (1.68 ≤ eta 11 1 ∧ eta 11 1 ≤ 1.6834) ∧ (0.8224 ≤ eta 11 2 ∧ eta 11 2 ≤ 0.8339) ∧
    (-1.3237 ≤ eta 11 4 ∧ eta 11 4 ≤ -1.3046) ∧ (-1.9192 ≤ eta 11 5 ∧ eta 11 5 ≤ -1.9184) ∧
    eta 11 3 = -1 - eta 11 1 - eta 11 2 - eta 11 4 - eta 11 5 := by
  have b := cos_bounds (k := 11) (l := 0.9592) (u := 0.9596) (by norm_num) (by norm_num) (by norm_num)
  have e1 := eta_one 11
  have e2 := eta_double 11 1
  have e4 := eta_double 11 2
  have e5 := eta_last (k := 11) (n := 5) (by norm_num)
  have es := sum_eta (k := 11) (n := 5) (e := 0) (by norm_num) (by norm_num) (by norm_num)
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add] at es
  norm_num at e1 e2 e4 e5 es b
  have es' : eta 11 1 + eta 11 2 + eta 11 3 + eta 11 4 + eta 11 5 = -1 := es
  have a1 : 1.68 ≤ eta 11 1 ∧ eta 11 1 ≤ 1.6834 := ⟨by nlinarith, by nlinarith⟩
  have a2 : 0.8224 ≤ eta 11 2 ∧ eta 11 2 ≤ 0.8339 := ⟨by nlinarith, by nlinarith⟩
  have a4 : -1.3237 ≤ eta 11 4 ∧ eta 11 4 ≤ -1.3046 := ⟨by nlinarith, by nlinarith⟩
  exact ⟨a1, a2, a4, ⟨by linarith, by linarith⟩, by linarith⟩

lemma eta_twelve : eta 12 1 = √3 ∧ eta 12 2 = 1 ∧ eta 12 3 = 0 ∧ eta 12 4 = -1 ∧ eta 12 5 = -√3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eta, show 2 * (((1 : ℕ) : ℝ) * Real.pi / (12 : ℕ)) = Real.pi / 6 by push_cast; ring,
      Real.cos_pi_div_six]; ring
  · rw [eta, show 2 * (((2 : ℕ) : ℝ) * Real.pi / (12 : ℕ)) = Real.pi / 3 by push_cast; ring,
      Real.cos_pi_div_three]; ring
  · rw [eta, show 2 * (((3 : ℕ) : ℝ) * Real.pi / (12 : ℕ)) = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two]; ring
  · rw [eta, show 2 * (((4 : ℕ) : ℝ) * Real.pi / (12 : ℕ)) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  · rw [eta, show 2 * (((5 : ℕ) : ℝ) * Real.pi / (12 : ℕ)) = Real.pi - Real.pi / 6 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]; ring

/-- The second coefficient of `q_1 q_2² q_5²` (times `(1 + x)^e`). -/
lemma second_coeff (k e : ℕ) {m : Fin 5 → ℕ} (h0 : m 0 = 1) (h1 : m 1 = 2) (h2 : m 2 = 0) (h3 : m 3 = 0)
    (h4 : m 4 = 2) (he : e ≤ 1) : (poly k 5 e m).coeff 2 = 5 + eta k 2 ^ 2 + eta k 5 ^ 2 +
      2 * eta k 1 * eta k 2 + 2 * eta k 1 * eta k 5 + 4 * eta k 2 * eta k 5 -
      e * (eta k 1 + 2 * eta k 2 + 2 * eta k 5) := by
  have c2 : ∀ j (P : ℝ[X]), (q k j * P).coeff 2 = P.coeff 2 - eta k j * P.coeff 1 + P.coeff 0 :=
    fun j P => q_mul_coeff_add_two k j 0 P
  have hP : poly k 5 e m = q k 1 * (q k 2 * (q k 2 * (q k 5 * (q k 5 * (X + 1) ^ e)))) := by
    simp only [poly, Fin.prod_univ_five, h0, h1, h2, h3, h4, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring_nf
  rw [hP]
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · simp only [c2, q_mul_coeff_one, q_mul_coeff_zero, pow_zero, coeff_one]
    norm_num; ring
  · simp only [c2, q_mul_coeff_one, q_mul_coeff_zero, pow_one, coeff_add, coeff_X, coeff_one]
    norm_num; ring

/-- The exponents with `m_1 = 1` and `m_2 ≥ 2` for `n = 5`. -/
lemma exponent_cases {a b c d : ℕ} (h : a + b + c + d = 4) (ha : 2 ≤ a) :
    (a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 2) ∨
    (a = 2 ∧ b = 2 ∧ c = 0 ∧ d = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 2 ∧ d = 0) ∨
    (a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
    (a = 2 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨ (a = 3 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
    (a = 3 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 3 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
    (a = 4 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  obtain ⟨h1, h2, h3⟩ : a ≤ 4 ∧ b ≤ 2 ∧ c ≤ 2 := by omega
  obtain rfl : d = 4 - a - b - c := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

lemma eleven_coeff_two {m : Fin 5 → ℕ} (h0 : m 0 = 1)
    (h' : m 1 = 2 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 2) : (poly 11 5 0 m).coeff 2 < 0 := by
  obtain ⟨b1, b2, b4, b5, e3⟩ := eta_eleven
  have p2 : eta 11 2 ^ 2 ≤ 0.8339 ^ 2 := by have := b2.1; gcongr; exact b2.2
  have p5 : eta 11 5 ^ 2 ≤ 1.9192 ^ 2 := by nlinarith
  have p12 : eta 11 1 * eta 11 2 ≤ 1.6834 * 0.8339 := by have := b2.1; gcongr; exact b1.2; exact b2.2
  have p15 : eta 11 1 * eta 11 5 ≤ 1.68 * -1.9184 := by nlinarith
  have p25 : eta 11 2 * eta 11 5 ≤ 0.8224 * -1.9184 := by nlinarith
  rw [second_coeff 11 0 h0 h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 (by norm_num)]
  norm_num
  linarith

lemma twelve_coeff_two {m : Fin 5 → ℕ} (h0 : m 0 = 1)
    (h' : m 1 = 2 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 2) : (poly 12 5 1 m).coeff 2 < 0 := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := eta_twelve
  have hr : 1.7 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [second_coeff 12 1 h0 h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 le_rfl, e1, e2, e5]
  norm_num
  nlinarith

lemma eleven_one {m : Fin 5 → ℕ} (hs : ∑ j, m j = 5) (h : ∀ t, 0 ≤ (poly 11 5 0 m).coeff t) (h0 : m 0 = 1) :
    m 1 ≤ 1 := by
  have a := h 1
  rw [poly_coeff_one] at a
  obtain ⟨b1, b2, b4, b5, e3⟩ := eta_eleven
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, h0] at a hs
  change (0 : ℝ) ≤ ((0 : ℕ) : ℝ) - (((1 : ℕ) : ℝ) * eta 11 1 + m 1 * eta 11 2 + m 2 * eta 11 3 + m 3 * eta 11 4 +
    m 4 * eta 11 5) at a
  rw [e3] at a
  by_contra hc
  obtain h' | h' | h' | h' | h' | h' | h' | h' | h' | h' := exponent_cases (a := m 1) (b := m 2) (c := m 3) (d := m 4)
    (by omega) (by omega)
  · linarith [eleven_coeff_two h0 h', h 2]
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := h'
    rw [h1, h2, h3, h4] at a; push_cast at a; linarith [b1.1, b1.2, b2.1, b2.2, b4.1, b4.2, b5.1, b5.2]

lemma eleven_two {m : Fin 5 → ℕ} (hs : ∑ j, m j = 5) (h : ∀ t, 0 ≤ (poly 11 5 0 m).coeff t) (h0 : m 0 = 1)
    (h1 : m 1 = 1) : m 2 ≤ 1 := by
  have a := h 1
  rw [poly_coeff_one] at a
  obtain ⟨b1, b2, b4, b5, e3⟩ := eta_eleven
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, h0, h1] at a hs
  change (0 : ℝ) ≤ ((0 : ℕ) : ℝ) - (((1 : ℕ) : ℝ) * eta 11 1 + ((1 : ℕ) : ℝ) * eta 11 2 + m 2 * eta 11 3 +
    m 3 * eta 11 4 + m 4 * eta 11 5) at a
  rw [e3] at a
  by_contra hc
  obtain h' | h' | h' : (m 2 = 2 ∧ m 3 = 1 ∧ m 4 = 0) ∨ (m 2 = 2 ∧ m 3 = 0 ∧ m 4 = 1) ∨
    (m 2 = 3 ∧ m 3 = 0 ∧ m 4 = 0) := by omega
  all_goals
    obtain ⟨h2, h3, h4⟩ := h'
    rw [h2, h3, h4] at a; push_cast at a; linarith [b1.1, b1.2, b2.1, b2.2, b4.1, b4.2, b5.1, b5.2]

lemma eleven_three {m : Fin 5 → ℕ} (hs : ∑ j, m j = 5) (h : ∀ t, 0 ≤ (poly 11 5 0 m).coeff t) (h0 : m 0 = 1)
    (h1 : m 1 = 1) (h2 : m 2 = 1) : m 3 ≤ 1 := by
  by_contra hc
  simp only [Fin.sum_univ_five] at hs
  obtain ⟨h3, h4⟩ : m 3 = 2 ∧ m 4 = 0 := by omega
  have a := h 3
  have hF : q 11 5 * poly 11 5 0 m = q 11 4 * geom 11 := by
    rw [← poly_one (k := 11) (n := 5) (e := 0) (by norm_num) (by norm_num), poly, poly]
    simp only [Fin.prod_univ_five, h0, h1, h2, h3, h4]
    change q 11 5 * ((q 11 1 ^ 1 * q 11 2 ^ 1 * q 11 3 ^ 1 * q 11 4 ^ 2 * q 11 5 ^ 0) * (X + 1) ^ 0) =
      q 11 4 * ((q 11 1 ^ 1 * q 11 2 ^ 1 * q 11 3 ^ 1 * q 11 4 ^ 1 * q 11 5 ^ 1) * (X + 1) ^ 0)
    ring
  rw [third_coeff (by norm_num) hF] at a
  obtain ⟨b1, b2, b4, b5, e3⟩ := eta_eleven
  have p : 1.76 ≤ eta 11 5 + eta 11 5 ^ 2 := by nlinarith
  nlinarith

lemma twelve_coeff_one {m : Fin 5 → ℕ} (h0 : m 0 = 1) (h : 0 < (poly 12 5 1 m).coeff 1) :
    0 < 1 - (√3 + m 1 - m 3 - m 4 * √3) := by
  rw [poly_coeff_one] at h
  obtain ⟨e1, e2, e3, e4, e5⟩ := eta_twelve
  simp only [Fin.sum_univ_five, h0] at h
  change (0 : ℝ) < ((1 : ℕ) : ℝ) - (((1 : ℕ) : ℝ) * eta 12 1 + m 1 * eta 12 2 + m 2 * eta 12 3 + m 3 * eta 12 4 +
    m 4 * eta 12 5) at h
  rw [e1, e2, e3, e4, e5] at h
  push_cast at h
  linarith

lemma twelve_one {m : Fin 5 → ℕ} (hs : ∑ j, m j = 5) (h : ∀ t < 12, 0 < (poly 12 5 1 m).coeff t)
    (h0 : m 0 = 1) : m 1 ≤ 1 := by
  have a := twelve_coeff_one h0 (h 1 (by norm_num))
  have hr : 1.7 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  simp only [Fin.sum_univ_five, h0] at hs
  by_contra hc
  obtain h' | h' | h' | h' | h' | h' | h' | h' | h' | h' := exponent_cases (a := m 1) (b := m 2) (c := m 3) (d := m 4)
    (by omega) (by omega)
  · linarith [twelve_coeff_two h0 h', h 2 (by norm_num)]
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := h'
    rw [h1, h3, h4] at a; push_cast at a; linarith

lemma twelve_two {m : Fin 5 → ℕ} (hs : ∑ j, m j = 5) (h : ∀ t < 12, 0 < (poly 12 5 1 m).coeff t)
    (h0 : m 0 = 1) (h1 : m 1 = 1) : m 2 ≤ 1 := by
  have a := twelve_coeff_one h0 (h 1 (by norm_num))
  have hr : 1.7 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  simp only [Fin.sum_univ_five, h0, h1] at hs
  by_contra hc
  obtain h' | h' | h' : (m 2 = 2 ∧ m 3 = 1 ∧ m 4 = 0) ∨ (m 2 = 2 ∧ m 3 = 0 ∧ m 4 = 1) ∨
    (m 2 = 3 ∧ m 3 = 0 ∧ m 4 = 0) := by omega
  all_goals
    obtain ⟨h2, h3, h4⟩ := h'
    rw [h1, h3, h4] at a; push_cast at a; linarith

/-! ## Small dice: no solution -/

variable {r : ℕ}

/-- Dice with at most 9 sides, or with 11 sides: all the dice are fair, for every `r`. -/
theorem all_fair {k : ℕ} (hk : k ≤ 9 ∨ k = 11) {p : Fin r → Fin k → ℝ} (hp : BehavesLikeFair p) (i : Fin r) :
    p i = fair k := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 11 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · funext t; exact t.elim0
  · obtain ⟨m, hm, hs, hn, -, hf, h0⟩ := dice_exponents (n := 0) (e := 0) rfl (by norm_num) hp
    exact hf i fun j => j.elim0
  · obtain ⟨m, hm, hs, hn, -, hf, h0⟩ := dice_exponents (n := 0) (e := 1) rfl (by norm_num) hp
    exact hf i fun j => j.elim0
  · obtain ⟨m, hm, hs, hn, -, hf, h0⟩ := dice_exponents (n := 1) (e := 0) rfl (by norm_num) hp
    exact hf i fun j => all_one (hm j) (fun i => h0 i j (by omega)) i
  · obtain ⟨m, hm, hs, hn, -, hf, h0⟩ := dice_exponents (n := 1) (e := 1) rfl (by norm_num) hp
    exact hf i fun j => all_one (hm j) (fun i => h0 i j (by omega)) i
  · obtain ⟨m, hm, hs, hn, -, hf, h0⟩ := dice_exponents (n := 2) (e := 0) rfl (by norm_num) hp
    have m0 := all_one (hm 0) fun i => h0 i 0 rfl
    refine hf i (Fin.forall_fin_two.2 ⟨m0 i, ?_⟩)
    have := hs i; rw [Fin.sum_univ_two, m0] at this; omega
  · obtain ⟨m, hm, hs, hn, -, hf, h0⟩ := dice_exponents (n := 2) (e := 1) rfl (by norm_num) hp
    have m0 := all_one (hm 0) fun i => h0 i 0 rfl
    refine hf i (Fin.forall_fin_two.2 ⟨m0 i, ?_⟩)
    have := hs i; rw [Fin.sum_univ_two, m0] at this; omega
  · obtain ⟨m, hm, hs, hn, -, hf, h0⟩ := dice_exponents (n := 3) (e := 0) rfl (by norm_num) hp
    have m0 := all_one (hm 0) fun i => h0 i 0 rfl
    have m1 := all_one (hm 1) fun i => seven (hs i) (hn i) (m0 i)
    refine hf i fun j => ?_
    have := hs i; rw [Fin.sum_univ_three, m0, m1] at this
    fin_cases j
    exacts [m0 i, m1 i, by change m i 2 = 1; omega]
  · obtain ⟨m, hm, hs, hn, -, hf, h0⟩ := dice_exponents (n := 3) (e := 1) rfl (by norm_num) hp
    have m0 := all_one (hm 0) fun i => h0 i 0 rfl
    have m1 := all_one (hm 1) fun i => eight (hs i) (hn i) (m0 i)
    refine hf i fun j => ?_
    have := hs i; rw [Fin.sum_univ_three, m0, m1] at this
    fin_cases j
    exacts [m0 i, m1 i, by change m i 2 = 1; omega]
  · obtain ⟨m, hm, hs, hn, -, hf, h0⟩ := dice_exponents (n := 4) (e := 0) rfl (by norm_num) hp
    have m0 := all_one (hm 0) fun i => h0 i 0 rfl
    have m1 := all_one (hm 1) fun i => nine_one (hs i) (hn i) (m0 i)
    have m2 := all_one (hm 2) fun i => nine_two (hs i) (hn i) (m0 i) (m1 i)
    refine hf i fun j => ?_
    have := hs i; rw [Fin.sum_univ_four, m0, m1, m2] at this
    fin_cases j
    exacts [m0 i, m1 i, m2 i, by change m i 3 = 1; omega]
  · obtain ⟨m, hm, hs, hn, -, hf, h0⟩ := dice_exponents (n := 5) (e := 0) rfl (by norm_num) hp
    have m0 := all_one (hm 0) fun i => h0 i 0 rfl
    have m1 := all_one (hm 1) fun i => eleven_one (hs i) (hn i) (m0 i)
    have m2 := all_one (hm 2) fun i => eleven_two (hs i) (hn i) (m0 i) (m1 i)
    have m3 := all_one (hm 3) fun i => eleven_three (hs i) (hn i) (m0 i) (m1 i) (m2 i)
    refine hf i fun j => ?_
    have := hs i; rw [Fin.sum_univ_five, m0, m1, m2, m3] at this
    fin_cases j
    exacts [m0 i, m1 i, m2 i, m3 i, by change m i 4 = 1; omega]

/-- Ten sides, all dice loaded: the number of dice is even. -/
theorem even_of_ten {p : Fin r → Fin 10 → ℝ} (hp : BehavesLikeFair p) (hl : ∀ i, p i ≠ fair 10) : Even r := by
  obtain ⟨m, hm, hs, hn, -, hf, h0⟩ := dice_exponents (n := 4) (e := 1) rfl (by norm_num) hp
  have m0 := all_one (hm 0) fun i => h0 i 0 rfl
  have m1 := all_one (hm 1) fun i => ten_one (hs i) (hn i) (m0 i)
  rw [← hm 2]
  refine even_sum _ fun i _ => ?_
  have := hs i; rw [Fin.sum_univ_four, m0, m1] at this
  have h2 : m i 2 ≠ 1 := fun h2 => hl i <| hf i fun j => by
    fin_cases j
    exacts [m0 i, m1 i, h2, by change m i 3 = 1; omega]
  obtain h | h : m i 2 = 0 ∨ m i 2 = 2 := by omega
  · rw [h]; exact Even.zero
  · rw [h]; exact even_two

/-- Ten sides, all probabilities positive: all the dice are fair. -/
theorem all_fair_of_ten_positive {p : Fin r → Fin 10 → ℝ} (hp : BehavesLikeFair p) (hpos : ∀ i t, 0 < p i t)
    (i : Fin r) : p i = fair 10 := by
  obtain ⟨m, hm, hs, hn, hq, hf, h0⟩ := dice_exponents (n := 4) (e := 1) rfl (by norm_num) hp
  have m0 := all_one (hm 0) fun i => h0 i 0 rfl
  have m1 := all_one (hm 1) fun i => ten_one (hs i) (hn i) (m0 i)
  have m2 := all_one (hm 2) fun i =>
    ten_two_positive (hs i) (hq i (hpos i) 1 (by norm_num)) (m0 i) (m1 i)
  refine hf i fun j => ?_
  have := hs i; rw [Fin.sum_univ_four, m0, m1, m2] at this
  fin_cases j
  exacts [m0 i, m1 i, m2 i, by change m i 3 = 1; omega]

/-- Twelve sides, all dice loaded, all probabilities positive: the number of dice is even. -/
theorem even_of_twelve_positive {p : Fin r → Fin 12 → ℝ} (hp : BehavesLikeFair p) (hpos : ∀ i t, 0 < p i t)
    (hl : ∀ i, p i ≠ fair 12) : Even r := by
  obtain ⟨m, hm, hs, hn, hq, hf, h0⟩ := dice_exponents (n := 5) (e := 1) rfl (by norm_num) hp
  have m0 := all_one (hm 0) fun i => h0 i 0 rfl
  have m1 := all_one (hm 1) fun i => twelve_one (hs i) (hq i (hpos i)) (m0 i)
  have m2 := all_one (hm 2) fun i => twelve_two (hs i) (hq i (hpos i)) (m0 i) (m1 i)
  rw [← hm 3]
  refine even_sum _ fun i _ => ?_
  have := hs i; rw [Fin.sum_univ_five, m0, m1, m2] at this
  have h2 : m i 3 ≠ 1 := fun h2 => hl i <| hf i fun j => by
    fin_cases j
    exacts [m0 i, m1 i, m2 i, h2, by change m i 4 = 1; omega]
  obtain h | h : m i 3 = 0 ∨ m i 3 = 2 := by omega
  · rw [h]; exact Even.zero
  · rw [h]; exact even_two

/-! ## The theorem -/

lemma dice_of_loaded {k : ℕ} (hk : 1 < k) (h : FairProduct k (Loaded k) r) :
    ∃ p : Fin r → Fin k → ℝ, BehavesLikeFair p ∧ ∀ i, p i ≠ fair k := by
  obtain ⟨P, hQ, hP⟩ := h
  obtain ⟨h1, h2⟩ := behavesLikeFair_toDie (by omega) P (fun i => (hQ i).1) (fun i => (hQ i).2.1) hP
  exact ⟨_, h2, fun i => toDie_ne_fair hk (h1 i) (hQ i).2.2⟩

lemma dice_of_positive {k : ℕ} (hk : 1 < k) (h : FairProduct k (Positive k) r) :
    ∃ p : Fin r → Fin k → ℝ, BehavesLikeFair p ∧ (∀ i, p i ≠ fair k) ∧ ∀ i t, 0 < p i t := by
  obtain ⟨P, hQ, hP⟩ := h
  obtain ⟨h1, h2⟩ := behavesLikeFair_toDie (by omega) P (fun i => (hQ i).1.1) (fun i => (hQ i).1.2.1) hP
  exact ⟨_, h2, fun i => toDie_ne_fair hk (h1 i) (hQ i).1.2.2,
    fun i t => div_pos ((hQ i).2 t t.2) (h1 i)⟩

lemma fair_isDie {k : ℕ} (hk : 0 < k) : IsDie (fair k) :=
  ⟨fun _ => by unfold fair; positivity, by simp [fair, hk.ne']⟩

/-- Fair dice can be added. -/
lemma BehavesLikeFair.append {k s : ℕ} (hk : 0 < k) {p : Fin r → Fin k → ℝ} (hp : BehavesLikeFair p) :
    BehavesLikeFair (Fin.append p fun _ : Fin s => fair k) := by
  refine ⟨fun i => ?_, (law_iff _).2 ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hp.isDie i
    · rw [Fin.append_right]; exact fair_isDie hk
  · have := (law_iff p).1 hp.law
    rw [Fin.prod_univ_add, pow_add, ← this]
    simp [diePoly_fair]

/-- **Theorem, part 1.** Let `r ≥ 2`. There are `r` loaded dice with `k` sides whose sum has the law of
the sum of `r` fair dice if and only if `k ≥ 12`, or `k = 10` and `r` is even. -/
theorem all_loaded_iff {k : ℕ} (hr : 2 ≤ r) :
    (∃ p : Fin r → Fin k → ℝ, BehavesLikeFair p ∧ ∀ i, p i ≠ fair k) ↔ 12 ≤ k ∨ (k = 10 ∧ Even r) := by
  constructor
  · rintro ⟨p, hp, hl⟩
    by_cases h : k ≤ 9 ∨ k = 11
    · exact absurd (all_fair h hp ⟨0, by omega⟩) (hl _)
    · obtain h | rfl : 12 ≤ k ∨ k = 10 := by omega
      · exact Or.inl h
      · exact Or.inr ⟨rfl, even_of_ten hp hl⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact dice_of_loaded (by omega) (loaded_of_twelve_le h hr)
    · exact dice_of_loaded (by omega) (loaded_ten h)

/-- **Theorem, part 2.** Let `r ≥ 2`. There are `r` dice with `k` sides, at least one of them loaded, whose
sum has the law of the sum of `r` fair dice if and only if `k = 10` or `k ≥ 12`. -/
theorem some_loaded_iff {k : ℕ} (hr : 2 ≤ r) :
    (∃ p : Fin r → Fin k → ℝ, BehavesLikeFair p ∧ ∃ i, p i ≠ fair k) ↔ k = 10 ∨ 12 ≤ k := by
  constructor
  · rintro ⟨p, hp, i, hi⟩
    by_contra h
    exact hi (all_fair (by omega) hp i)
  · intro h
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨p, hp, hl⟩ : ∃ p : Fin 2 → Fin k → ℝ, BehavesLikeFair p ∧ ∀ i, p i ≠ fair k :=
      (all_loaded_iff le_rfl).2 (h.symm.imp id fun h => ⟨h, even_two⟩)
    exact ⟨_, hp.append (by omega), Fin.castAdd s 0, by rw [Fin.append_left]; exact hl 0⟩

/-- **Theorem, part 3.** Let `r ≥ 2`. There are `r` loaded dice with `k` sides and only positive
probabilities whose sum has the law of the sum of `r` fair dice if and only if `k ≥ 13`, or `k = 12` and `r`
is even. -/
theorem all_loaded_positive_iff {k : ℕ} (hr : 2 ≤ r) :
    (∃ p : Fin r → Fin k → ℝ, BehavesLikeFair p ∧ (∀ i, p i ≠ fair k) ∧ ∀ i t, 0 < p i t) ↔
      13 ≤ k ∨ (k = 12 ∧ Even r) := by
  constructor
  · rintro ⟨p, hp, hl, hpos⟩
    by_cases h : k ≤ 9 ∨ k = 11
    · exact absurd (all_fair h hp ⟨0, by omega⟩) (hl _)
    · obtain h | rfl | rfl : 13 ≤ k ∨ k = 12 ∨ k = 10 := by omega
      · exact Or.inl h
      · exact Or.inr ⟨rfl, even_of_twelve_positive hp hpos hl⟩
      · exact absurd (all_fair_of_ten_positive hp hpos ⟨0, by omega⟩) (hl _)
  · rintro (h | ⟨rfl, h⟩)
    · exact dice_of_positive (by omega) (positive_of_thirteen_le h hr)
    · exact dice_of_positive (by omega) (positive_twelve h)

/-- **Theorem, part 3, second half.** If only at least one of the dice has to be loaded, and all
probabilities have to be positive, the condition is `k ≥ 12`. -/
theorem some_loaded_positive_iff {k : ℕ} (hr : 2 ≤ r) :
    (∃ p : Fin r → Fin k → ℝ, BehavesLikeFair p ∧ (∃ i, p i ≠ fair k) ∧ ∀ i t, 0 < p i t) ↔ 12 ≤ k := by
  constructor
  · rintro ⟨p, hp, ⟨i, hi⟩, hpos⟩
    by_contra h
    by_cases h' : k ≤ 9 ∨ k = 11
    · exact hi (all_fair h' hp i)
    · obtain rfl : k = 10 := by omega
      exact hi (all_fair_of_ten_positive hp hpos i)
  · intro h
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨p, hp, hl, hpos⟩ : ∃ p : Fin 2 → Fin k → ℝ, BehavesLikeFair p ∧ (∀ i, p i ≠ fair k) ∧
        ∀ i t, 0 < p i t :=
      (all_loaded_positive_iff le_rfl).2
        ((Nat.lt_or_eq_of_le h).imp id fun h => ⟨h.symm, even_two⟩)
    refine ⟨_, hp.append (by omega), ⟨Fin.castAdd s 0, by rw [Fin.append_left]; exact hl 0⟩, fun i t => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hpos i t
    · rw [Fin.append_right, fair]
      have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      positivity

/-! ## The examples with twelve sides -/

/-- The two dice with twelve sides, in 8ths and in 18ths. -/
def twoDice : Fin 2 → Fin 12 → ℝ :=
  ![fun t => ![1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1] t / 8,
    fun t => ![1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1] t / 18]

/-- The three dice with twelve sides, in 6ths, in 18ths and in 16ths. -/
def threeDice : Fin 3 → Fin 12 → ℝ :=
  ![fun t => ![1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] t / 6,
    fun t => ![1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1] t / 18,
    fun t => ![1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1] t / 16]

lemma diePoly_div {k : ℕ} (a : Fin k → ℝ) (c : ℝ) :
    diePoly (fun t => a t / c) = C (1 / c) * diePoly a := by
  rw [diePoly, diePoly, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, ← C_mul]; congr 2; ring

/-- The two dice are loaded, and their sum behaves like the sum of two fair dice. -/
theorem twoDice_spec : BehavesLikeFair twoDice ∧ ∀ i, twoDice i ≠ fair 12 := by
  refine ⟨⟨fun i => ⟨fun t => ?_, ?_⟩, (law_iff _).2 ?_⟩, fun i h => ?_⟩
  · fin_cases i <;> fin_cases t <;> (simp [twoDice]; try norm_num)
  · fin_cases i <;> (simp [twoDice, Fin.sum_univ_succ]; norm_num)
  · simp only [Fin.prod_univ_two, twoDice, Matrix.cons_val_zero, Matrix.cons_val_one, diePoly_div]
    rw [show ∀ a b c d : ℝ[X], a * b * (c * d) = a * c * (b * d) by intros; ring, ← C_mul, mul_pow, ← C_pow]
    congr 1
    · congr 1; norm_num
    · simp [diePoly, geom, Fin.sum_univ_succ, sum_range_succ, show (C 2 : ℝ[X]) = 2 from rfl]
      ring
  · have := congrFun h 1
    fin_cases i <;> (simp [twoDice, fair] at this; try norm_num at this)

lemma threeDice_prod :
    diePoly ![1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] * diePoly ![1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1] *
      diePoly ![1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1] = geom 12 ^ 3 := by
  have h2 : (C 2 : ℝ[X]) = 2 := rfl
  have hA : diePoly ![1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] =
      (X + 1) * (X ^ 2 - X + 1) ^ 2 * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 2 + 1) := by
    simp [diePoly, Fin.sum_univ_succ]; ring
  have hB : diePoly ![1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1] =
      (X + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 - X ^ 2 + 1) := by
    simp [diePoly, Fin.sum_univ_succ, h2]; ring
  have hC : diePoly ![1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1] =
      (X + 1) * (X ^ 2 + 1) ^ 3 * (X ^ 4 - X ^ 2 + 1) := by
    simp [diePoly, Fin.sum_univ_succ, h2]; ring
  have hG : geom 12 =
      (X + 1) * (X ^ 2 + 1) * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 2 + 1) := by
    simp [geom, sum_range_succ]; ring
  rw [hA, hB, hC, hG]
  generalize (X + 1 : ℝ[X]) = a, (X ^ 2 + 1 : ℝ[X]) = b, (X ^ 2 - X + 1 : ℝ[X]) = c,
    (X ^ 2 + X + 1 : ℝ[X]) = d, (X ^ 4 - X ^ 2 + 1 : ℝ[X]) = e
  ring

/-- The three dice are loaded, and their sum behaves like the sum of three fair dice. -/
theorem threeDice_spec : BehavesLikeFair threeDice ∧ ∀ i, threeDice i ≠ fair 12 := by
  refine ⟨⟨fun i => ⟨fun t => ?_, ?_⟩, (law_iff _).2 ?_⟩, fun i h => ?_⟩
  · fin_cases i <;> fin_cases t <;> (simp [threeDice]; try norm_num)
  · fin_cases i <;> (simp [threeDice, Fin.sum_univ_succ]; norm_num)
  · simp only [Fin.prod_univ_three, threeDice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, diePoly_div]
    rw [show ∀ a b c d e f : ℝ[X], a * b * (c * d) * (e * f) = a * c * e * (b * d * f) by intros; ring,
      ← C_mul, ← C_mul, mul_pow, ← C_pow, threeDice_prod]
    congr 2; norm_num
  · have := congrFun h 1
    fin_cases i <;> (simp [threeDice, fair] at this; try norm_num at this)

end LoadedDice

#print axioms LoadedDice.all_loaded_iff
#print axioms LoadedDice.some_loaded_iff
#print axioms LoadedDice.all_loaded_positive_iff
#print axioms LoadedDice.some_loaded_positive_iff
#print axioms LoadedDice.all_fair
#print axioms LoadedDice.twoDice_spec
#print axioms LoadedDice.threeDice_spec
