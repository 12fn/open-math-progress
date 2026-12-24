import Mathlib

/-!
# Symmetrized Chebyshev polynomials: when are all coefficients nonnegative?

`Rn k c n = T_n((c / (2k)) ∑ (x_i + 1/x_i))` and `Sn k c n = U_n((c / (2k)) ∑ (x_i + 1/x_i))` are Laurent
polynomials in `k` variables (I. Rivin, 2003/2005). Main results, at the end of the file:

* `Rn_nonneg_iff`: for `k ≥ 1`, all coefficients of all `Rn k c n` are nonnegative iff `c ≥ √k`.
* `Sn_nonneg_iff`: for `k ≥ 2`, all coefficients of all `Sn k c n` are nonnegative iff `c ≥ √(k/2)`.
* `Sn_nonneg_iff_one`: for `k = 1` the bound for `Sn` is `c ≥ 1`.
* `power_not_enough`: no bound `c = A k ^ ε` with `ε < 1/2` is enough.
-/

open PowerSeries

set_option linter.unusedSimpArgs false

namespace SymCheb

/-! ### Power series with coefficients in a cone -/

section Cone
variable {R : Type*} [CommRing R] (P : Subsemiring R)

/-- Power series with all coefficients in `P`. -/
def PP : Subsemiring R⟦X⟧ where
  carrier := {f | ∀ n, coeff n f ∈ P}
  mul_mem' {f g} hf hg n := by
    rw [coeff_mul]; exact P.sum_mem fun x _ => P.mul_mem (hf _) (hg _)
  one_mem' n := by
    rw [coeff_one]; split_ifs; exacts [P.one_mem, P.zero_mem]
  add_mem' {f g} hf hg n := by
    rw [map_add]; exact P.add_mem (hf n) (hg n)
  zero_mem' n := by simp [P.zero_mem]

variable {P}

lemma mem_PP {f : R⟦X⟧} : f ∈ PP P ↔ ∀ n, coeff n f ∈ P := Iff.rfl

lemma X_mem : (X : R⟦X⟧) ∈ PP P := fun n => by
  rw [coeff_X]; split_ifs; exacts [P.one_mem, P.zero_mem]

lemma C_mem {a : R} (h : a ∈ P) : C a ∈ PP P := fun n => by
  rw [coeff_C]; split_ifs; exacts [h, P.zero_mem]

lemma coeff_mul_mem {f g : R⟦X⟧} {n : ℕ} (hf : ∀ m ≤ n, coeff m f ∈ P) (hg : ∀ m ≤ n, coeff m g ∈ P) :
    coeff n (f * g) ∈ P := by
  rw [coeff_mul]
  refine P.sum_mem fun x hx => P.mul_mem (hf _ ?_) (hg _ ?_) <;>
  · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega

/-- The induction principle: a series that is given by a positive recursion is positive. -/
lemma mem_of_rec {f g h D : R⟦X⟧} (hf : f ∈ PP P) (hg : g ∈ PP P) (hh : h ∈ PP P)
    (e : D = f + X * (g * D + h * (D * D))) : D ∈ PP P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [e, map_add]
    refine P.add_mem (hf n) ?_
    cases n with
    | zero => simp [P.zero_mem]
    | succ n =>
      rw [coeff_succ_X_mul, map_add]
      have hD : ∀ m ≤ n, coeff m D ∈ P := fun m hm => ih m (by omega)
      exact P.add_mem (coeff_mul_mem (fun m _ => hg m) hD)
        (coeff_mul_mem (fun m _ => hh m) fun m hm =>
          coeff_mul_mem (fun l hl => hD l (by omega)) fun l hl => hD l (by omega))

/-- `1 / (1 - X g)` is positive if `g` is. -/
lemma exists_geom {g : R⟦X⟧} (hg : g ∈ PP P) : ∃ G ∈ PP P, G * (1 - X * g) = 1 := by
  have h : (1 - X * g) * invOfUnit (1 - X * g) 1 = 1 := mul_invOfUnit _ _ (by simp)
  refine ⟨_, mem_of_rec (f := 1) (g := g) (h := 0) (PP P).one_mem hg (PP P).zero_mem ?_,
    by rw [mul_comm]; exact h⟩
  linear_combination h

lemma exists_shift {H : R⟦X⟧} (hH : H ∈ PP P) (h0 : coeff 0 H = 1) : ∃ h ∈ PP P, H = 1 + X * h := by
  refine ⟨mk fun n => coeff (n + 1) H, fun n => by simpa using hH (n + 1), ?_⟩
  ext n
  cases n with
  | zero => simpa using h0
  | succ n => simp [coeff_succ_X_mul, coeff_one]

/-- The denominator `1 - S t + w t²`. -/
noncomputable def E (S w : R) : R⟦X⟧ := 1 - C S * X + C w * X ^ 2

lemma const_inv {S w : R} {H : R⟦X⟧} (h : H * E S w = 1) : coeff 0 H = 1 := by
  have := congrArg (coeff 0) h
  simpa [E, coeff_mul] using this

variable (P) in
/-- `1 / (1 - S t + w t²)` is positive. -/
def GoodU (S w : R) : Prop := ∃ H ∈ PP P, H * E S w = 1

variable (P) in
/-- Also `(S t - 2 w t²) / (1 - S t + w t²)` is positive. -/
def GoodT (S w : R) : Prop :=
  ∃ H ∈ PP P, H * E S w = 1 ∧ (C S * X - 2 * C w * X ^ 2) * H ∈ PP P

lemma glue_aux {S w S' w' : R} {H H' : R⟦X⟧} (hH : H ∈ PP P) (hH' : H' ∈ PP P)
    (h : H * E S w = 1) (h' : H' * E S' w' = 1) :
    ∃ G ∈ PP P, (H * H' * G) * E (S + S') (w + w') = 1 := by
  obtain ⟨a, ha, ea⟩ := exists_shift hH (const_inv h)
  obtain ⟨b, hb, eb⟩ := exists_shift hH' (const_inv h')
  obtain ⟨G, hG, eG⟩ := exists_geom (P := P) (g := a * (X * b))
    ((PP P).mul_mem ha ((PP P).mul_mem X_mem hb))
  refine ⟨G, hG, ?_⟩
  have e : E (S + S') (w + w') = E S w + E S' w' - 1 := by simp only [E, map_add]; ring
  have e1 : X * (a * (X * b)) = (H - 1) * (H' - 1) := by rw [ea, eb]; ring
  rw [e1] at eG
  rw [e]
  linear_combination eG + H' * G * h + H * G * h'

lemma GoodU.glue {S w S' w' : R} (h : GoodU P S w) (h' : GoodU P S' w') :
    GoodU P (S + S') (w + w') := by
  obtain ⟨H, hH, e⟩ := h
  obtain ⟨H', hH', e'⟩ := h'
  obtain ⟨G, hG, eG⟩ := glue_aux hH hH' e e'
  exact ⟨_, (PP P).mul_mem ((PP P).mul_mem hH hH') hG, eG⟩

lemma GoodT.glue {S w S' w' : R} (h : GoodT P S w) (h' : GoodT P S' w') :
    GoodT P (S + S') (w + w') := by
  obtain ⟨H, hH, e, n⟩ := h
  obtain ⟨H', hH', e', n'⟩ := h'
  obtain ⟨G, hG, eG⟩ := glue_aux hH hH' e e'
  refine ⟨_, (PP P).mul_mem ((PP P).mul_mem hH hH') hG, eG, ?_⟩
  have := (PP P).add_mem ((PP P).mul_mem ((PP P).mul_mem n hH') hG)
    ((PP P).mul_mem ((PP P).mul_mem n' hH) hG)
  convert this using 1
  simp only [map_add]; ring

lemma lower_aux {S w d : R} {H : R⟦X⟧} (hd : d ∈ P) (hH : H ∈ PP P) (h : H * E S (w + d) = 1) :
    ∃ G ∈ PP P, (H * G) * E S w = 1 := by
  obtain ⟨G, hG, eG⟩ := exists_geom (P := P) (g := C d * X * H)
    ((PP P).mul_mem ((PP P).mul_mem (C_mem hd) X_mem) hH)
  refine ⟨G, hG, ?_⟩
  have e : E S w = E S (w + d) - C d * X ^ 2 := by simp only [E, map_add]; ring
  rw [e]
  linear_combination eG + G * h

lemma GoodU.lower {S w d : R} (hd : d ∈ P) (h : GoodU P S (w + d)) : GoodU P S w := by
  obtain ⟨H, hH, e⟩ := h
  obtain ⟨G, hG, eG⟩ := lower_aux hd hH e
  exact ⟨_, (PP P).mul_mem hH hG, eG⟩

lemma GoodT.lower {S w d : R} (hd : d ∈ P) (h : GoodT P S (w + d)) : GoodT P S w := by
  obtain ⟨H, hH, e, n⟩ := h
  obtain ⟨G, hG, eG⟩ := lower_aux hd hH e
  refine ⟨_, (PP P).mul_mem hH hG, eG, ?_⟩
  have := (PP P).add_mem ((PP P).mul_mem n hG) ((PP P).mul_mem ((PP P).mul_mem
    ((PP P).mul_mem ((PP P).add_mem (PP P).one_mem (PP P).one_mem) (C_mem hd))
    ((PP P).pow_mem X_mem 2)) ((PP P).mul_mem hH hG))
  convert this using 1
  simp only [map_add]; ring

/-- One variable. -/
lemma goodT_one {x y : R} (hx : x ∈ P) (hy : y ∈ P) (h : x * y = 1) : GoodT P (x + y) 1 := by
  obtain ⟨G, hG, eG⟩ := exists_geom (P := P) (C_mem hx)
  obtain ⟨F, hF, eF⟩ := exists_geom (P := P) (C_mem hy)
  have hC : (C x * C y : R⟦X⟧) = 1 := by rw [← map_mul, h, map_one]
  refine ⟨_, (PP P).mul_mem hG hF, ?_, ?_⟩
  · simp only [E, map_add, map_one]
    linear_combination eG + G * (1 - X * C x) * eF - G * F * X ^ 2 * hC
  · have := (PP P).add_mem ((PP P).mul_mem ((PP P).mul_mem (C_mem hx) X_mem) hG)
      ((PP P).mul_mem ((PP P).mul_mem (C_mem hy) X_mem) hF)
    convert this using 1
    simp only [map_add, map_one]
    linear_combination C x * X * G * eF + C y * X * F * eG + 2 * G * F * X ^ 2 * hC

/-! ### Three variables from two -/

/-- The recursion behind `η`: paths that never go below level zero in the third direction. -/
noncomputable def etaC (σ : R) : ℕ → R
  | 0 => 1
  | 1 => σ
  | n + 2 => σ * etaC σ (n + 1) - 6 * etaC σ n
      + ∑ i : Fin (n + 1), etaC σ i * etaC σ (n - i)
decreasing_by all_goals omega

lemma eta_eq (σ : R) : (mk (etaC σ)) = 1 + C σ * X * mk (etaC σ) - 6 * X ^ 2 * mk (etaC σ)
    + X ^ 2 * (mk (etaC σ)) ^ 2 := by
  have e6 : (6 : R⟦X⟧) = C 6 := (map_ofNat C 6).symm
  ext n
  match n with
  | 0 => simp [etaC]
  | 1 =>
    have h1 : ∀ f : R⟦X⟧, coeff 1 (X ^ 2 * f) = 0 := fun f => by
      rw [coeff_X_pow_mul']; simp
    rw [e6, mul_assoc, mul_assoc, map_add, map_sub, map_add, coeff_C_mul, coeff_C_mul, h1, h1,
      show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
    simp [etaC, coeff_one]
  | n + 2 =>
    rw [e6, mul_assoc, mul_assoc, map_add, map_sub, map_add, coeff_C_mul, coeff_C_mul,
      coeff_X_pow_mul, coeff_X_pow_mul, show n + 2 = (n + 1) + 1 from rfl, coeff_succ_X_mul,
      pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
    simp only [coeff_mk, coeff_one]
    rw [etaC]; simp

lemma ofNat_mem (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R⟦X⟧) ∈ PP P := by
  rw [← Nat.cast_ofNat]; exact natCast_mem _ _

/-- Membership in the cone by the shape of the term. -/
macro "pp" : tactic => `(tactic| repeat' first
  | with_reducible assumption | with_reducible exact X_mem | with_reducible exact ofNat_mem _
  | with_reducible exact one_mem _ | with_reducible apply add_mem | with_reducible apply mul_mem
  | with_reducible apply pow_mem)

lemma expand_aux {W : R⟦X⟧} {a b c d : R} (hW : W ∈ PP P) (w0 : coeff 0 W = 1) (w1 : coeff 1 W = a)
    (w2 : coeff 2 W = b) (w3 : coeff 3 W = c) (w4 : coeff 4 W = d) :
    ∃ V ∈ PP P, W = 1 + C a * X + C b * X ^ 2 + C c * X ^ 3 + C d * X ^ 4 + X ^ 5 * V := by
  refine ⟨mk fun n => coeff (n + 5) W, fun n => by simpa using hW (n + 5), ?_⟩
  ext n
  match n with
  | 0 => rw [w0]; simp
  | 1 => rw [w1]; simp [coeff_X_pow_mul', coeff_one, coeff_X_pow]
  | 2 => rw [w2]; simp [coeff_X_pow_mul', coeff_one, coeff_X_pow, coeff_X]
  | 3 => rw [w3]; simp [coeff_X_pow_mul', coeff_one, coeff_X_pow, coeff_X]
  | 4 => rw [w4]; simp [coeff_X_pow_mul', coeff_one, coeff_X_pow, coeff_X]
  | n + 5 =>
    simp only [map_add, coeff_X_pow_mul, coeff_mk, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    simp

lemma expand {σ : R} {W : R⟦X⟧} (hW : W ∈ PP P) (h : W * E σ 4 = 1) :
    σ ^ 4 - 12 * σ ^ 2 + 16 ∈ P ∧
    ∃ V ∈ PP P, W = 1 + C σ * X + C (σ ^ 2 - 4) * X ^ 2 + C (σ ^ 3 - 8 * σ) * X ^ 3
      + C (σ ^ 4 - 12 * σ ^ 2 + 16) * X ^ 4 + X ^ 5 * V := by
  have w0 := const_inv h
  have e : W = 1 + X * (C σ * W) - X ^ 2 * (C 4 * W) := by
    unfold E at h; linear_combination h
  have w1 : coeff 1 W = σ := by
    rw [e, map_sub, map_add, coeff_X_pow_mul', show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
      coeff_C_mul, w0]
    simp [coeff_one]
  have wr : ∀ n, coeff (n + 2) W = σ * coeff (n + 1) W - 4 * coeff n W := fun n => by
    conv_lhs => rw [e]
    rw [map_sub, map_add, coeff_X_pow_mul, show n + 2 = (n + 1) + 1 from rfl, coeff_succ_X_mul,
      coeff_C_mul, coeff_C_mul]
    simp [coeff_one]
  have w2 : coeff 2 W = σ ^ 2 - 4 := by rw [wr 0, w0, w1]; ring
  have w3 : coeff 3 W = σ ^ 3 - 8 * σ := by rw [wr 1, w1, w2]; ring
  have w4 : coeff 4 W = σ ^ 4 - 12 * σ ^ 2 + 16 := by rw [wr 2, w2, w3]; ring
  exact ⟨w4 ▸ hW 4, expand_aux hW w0 w1 w2 w3 w4⟩

/-- The heart of the step from two variables to three, for series `s`, `W`, `V`, `η`. -/
lemma three_core {s W V η : R⟦X⟧} (hs : s ∈ PP P) (hW : W ∈ PP P) (hV : V ∈ PP P)
    (H2 : s ^ 2 - 4 ∈ PP P) (H3 : s ^ 3 - 9 * s ∈ PP P) (H4 : s ^ 4 - 10 * s ^ 2 + 4 ∈ PP P)
    (H4' : s ^ 4 - 12 * s ^ 2 + 16 ∈ PP P) (eW : W * (1 - s * X + 4 * X ^ 2) = 1)
    (eV : W = 1 + s * X + (s ^ 2 - 4) * X ^ 2 + (s ^ 3 - 8 * s) * X ^ 3
      + (s ^ 4 - 12 * s ^ 2 + 16) * X ^ 4 + X ^ 5 * V)
    (hη : η = 1 + s * X * η - 6 * X ^ 2 * η + X ^ 2 * η ^ 2) :
    ∃ M ∈ PP P, η = 1 + s * X - X ^ 2 + M ∧ η ^ 2 - 1 ∈ PP P := by
  obtain ⟨p2, e2⟩ : ∃ p, p = s ^ 2 - 4 := ⟨_, rfl⟩
  obtain ⟨p3, e3⟩ : ∃ p, p = s ^ 3 - 9 * s := ⟨_, rfl⟩
  obtain ⟨p4, e4⟩ : ∃ p, p = s ^ 4 - 10 * s ^ 2 + 4 := ⟨_, rfl⟩
  obtain ⟨q4, e4'⟩ : ∃ p, p = s ^ 4 - 12 * s ^ 2 + 16 := ⟨_, rfl⟩
  rw [← e2] at H2; rw [← e3] at H3; rw [← e4] at H4; rw [← e4'] at H4'
  obtain ⟨K, eK⟩ : ∃ K, K = W - 1 + 3 * X ^ 2 * W := ⟨_, rfl⟩
  have hK : K ∈ PP P := by
    have : K = s * X + p2 * X ^ 2 + p3 * X ^ 3 + s * X ^ 3 + q4 * X ^ 4 + X ^ 5 * V
        + 3 * X ^ 2 * W := by
      rw [eK, e2, e3, e4']; linear_combination eV
    rw [this]; pp
  obtain ⟨X0, eX0⟩ : ∃ X0, X0 = W - 1 - s * X - s * X ^ 3 := ⟨_, rfl⟩
  have hX0 : X0 ∈ PP P := by
    have : X0 = p2 * X ^ 2 + p3 * X ^ 3 + q4 * X ^ 4 + X ^ 5 * V := by
      rw [eX0, e2, e3, e4']; linear_combination eV
    rw [this]; pp
  obtain ⟨F, eF⟩ : ∃ F, F = (s * X - X ^ 2) * X0 - s * X ^ 3 := ⟨_, rfl⟩
  have hF : F ∈ PP P := by
    have : F = p3 * X ^ 3 + 4 * s * X ^ 3 + p4 * X ^ 4 + X ^ 5 * V + s * X ^ 5
        + 3 * X ^ 5 * (p3 + s + q4 * X + X ^ 2 * V) := by
      rw [eF, eX0, e3, e4, e4']; linear_combination -eW + (1 + 3 * X ^ 2) * eV
    rw [this]; pp
  obtain ⟨Z, eZ⟩ : ∃ Z, Z = 4 * X ^ 4 + 4 * X ^ 5 * s := ⟨_, rfl⟩
  have hZ : Z ∈ PP P := by rw [eZ]; pp
  obtain ⟨A, eA⟩ : ∃ A, A = X0 + W * Z := ⟨_, rfl⟩
  have hA : A ∈ PP P := by rw [eA]; pp
  obtain ⟨D, eD⟩ : ∃ D, D = (η - 1) ^ 2 - X ^ 2 * s ^ 2 := ⟨_, rfl⟩
  have eM : η - 1 - s * X + X ^ 2 = A + X ^ 2 * W * D := by
    rw [eA, eX0, eZ, eD]
    linear_combination (W * hη - η * eW) - X ^ 2 * (1 + s * X) * eW
  have hD : D ∈ PP P := by
    refine mem_of_rec (f := 2 * F + 2 * K * Z + A ^ 2 + X ^ 4)
      (g := 2 * K * X + 2 * A * X * W) (h := X ^ 3 * W ^ 2) (by pp) (by pp) (by pp) ?_
    have e1 : D = 2 * (s * X - X ^ 2) * (A + X ^ 2 * W * D) - 2 * X ^ 3 * s
        + (A + X ^ 2 * W * D) ^ 2 + X ^ 4 := by
      rw [← eM, eD]; ring
    have e2 : (s * X - X ^ 2) * W = K := by rw [eK]; linear_combination -eW
    have e3 : (s * X - X ^ 2) * A = F + s * X ^ 3 + K * Z := by
      rw [← e2, eA, eF]; ring
    linear_combination e1 + 2 * e3 + 2 * X ^ 2 * D * e2
  refine ⟨A + X ^ 2 * W * D, by pp, by linear_combination eM, ?_⟩
  have : η ^ 2 - 1 = 2 * s * X + 2 * (A + X ^ 2 * W * D) + D + X ^ 2 * p2 + 2 * X ^ 2 := by
    rw [← eM, eD, e2]; ring
  rw [this]; pp

/-- The last step: from `η` to three variables. -/
lemma three_final {s u v η M : R⟦X⟧} (hs : s ∈ PP P) (hu : u ∈ PP P) (hv : v ∈ PP P)
    (hM : M ∈ PP P) (huv : u * v = 1) (e : η = 1 + s * X - X ^ 2 + M) (hQ1 : η ^ 2 - 1 ∈ PP P)
    (hη : η = 1 + s * X * η - 6 * X ^ 2 * η + X ^ 2 * η ^ 2) :
    ∃ H ∈ PP P, H * (1 - (s + (u + v)) * X + 6 * X ^ 2) = 1 := by
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = η ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ q, q = η ^ 2 - 1 := ⟨_, rfl⟩
  rw [← eq] at hQ1
  have hQ : Q ∈ PP P := by
    have : Q = q + 1 := by rw [eQ, eq]; ring
    rw [this]; pp
  obtain ⟨G, hG, eG⟩ := exists_geom (P := P) (g := X * Q) (by pp)
  obtain ⟨G1, hG1, eG1⟩ := exists_geom (P := P) (g := X * u ^ 2 * Q) (by pp)
  obtain ⟨G2, hG2, eG2⟩ := exists_geom (P := P) (g := X * v ^ 2 * Q) (by pp)
  obtain ⟨B, eB⟩ : ∃ B, B = η * G := ⟨_, rfl⟩
  have hB : B ∈ PP P := by
    have : B = 1 + X ^ 2 * q * G + (s * X + M) * G := by
      rw [eB, eq]
      rw [eQ] at eG
      linear_combination G * e + eG
    rw [this]; pp
  refine ⟨B + (u * X * Q * G + u ^ 2 * X ^ 2 * Q * B) * G1
    + (v * X * Q * G + v ^ 2 * X ^ 2 * Q * B) * G2, by pp, ?_⟩
  rw [eQ] at eG eG1 eG2 ⊢
  have k : η * (1 - (s + (u + v)) * X + 6 * X ^ 2) = (1 - u * X * η) * (1 - v * X * η) := by
    linear_combination hη - X ^ 2 * η ^ 2 * huv
  have k1 : (B + (u * X * η ^ 2 * G + u ^ 2 * X ^ 2 * η ^ 2 * B) * G1
      + (v * X * η ^ 2 * G + v ^ 2 * X ^ 2 * η ^ 2 * B) * G2) = η * G * (1
        + (u * X * η + u ^ 2 * X ^ 2 * η ^ 2) * G1 + (v * X * η + v ^ 2 * X ^ 2 * η ^ 2) * G2) := by
    rw [eB]; ring
  have k2 : (1 - u * X * η) * ((u * X * η + u ^ 2 * X ^ 2 * η ^ 2) * G1) = u * X * η := by
    linear_combination u * X * η * eG1
  have k3 : (1 - v * X * η) * ((v * X * η + v ^ 2 * X ^ 2 * η ^ 2) * G2) = v * X * η := by
    linear_combination v * X * η * eG2
  rw [k1]
  calc _ = G * (1 + (u * X * η + u ^ 2 * X ^ 2 * η ^ 2) * G1
        + (v * X * η + v ^ 2 * X ^ 2 * η ^ 2) * G2)
          * (η * (1 - (s + (u + v)) * X + 6 * X ^ 2)) := by ring
    _ = G * ((1 - u * X * η) * (1 - v * X * η) + (1 - v * X * η) * (u * X * η)
          + (1 - u * X * η) * (v * X * η)) := by
        rw [k]; linear_combination G * (1 - v * X * η) * k2 + G * (1 - u * X * η) * k3
    _ = 1 := by linear_combination eG - G * X ^ 2 * η ^ 2 * huv

/-- The step from two variables to three. -/
lemma goodU_three {σ z z' : R} (hσ : σ ∈ P) (hz : z ∈ P) (hz' : z' ∈ P) (hzz : z * z' = 1)
    (h2 : σ ^ 2 - 4 ∈ P) (h3 : σ ^ 3 - 9 * σ ∈ P) (h4 : σ ^ 4 - 10 * σ ^ 2 + 4 ∈ P)
    (h : GoodU P σ 4) : GoodU P (σ + (z + z')) 6 := by
  obtain ⟨W, hW, eW⟩ := h
  obtain ⟨h4', V, hV, eV⟩ := expand hW eW
  have hC : (C z * C z' : R⟦X⟧) = 1 := by rw [← map_mul, hzz, map_one]
  have H2 : C (σ ^ 2 - 4) ∈ PP P := C_mem h2
  have H3 : C (σ ^ 3 - 9 * σ) ∈ PP P := C_mem h3
  have H4 : C (σ ^ 4 - 10 * σ ^ 2 + 4) ∈ PP P := C_mem h4
  have H4' : C (σ ^ 4 - 12 * σ ^ 2 + 16) ∈ PP P := C_mem h4'
  have cn : ∀ n : ℕ, [n.AtLeastTwo] → (C (OfNat.ofNat n) : R⟦X⟧) = OfNat.ofNat n :=
    fun n _ => map_ofNat C n
  simp only [E, map_add, map_sub, map_mul, map_pow, cn] at eW eV H2 H3 H4 H4'
  obtain ⟨M, hM, eM, hQ⟩ := three_core (C_mem hσ) hW hV H2 H3 H4 H4' eW eV (eta_eq σ)
  obtain ⟨H, hH, e⟩ := three_final (C_mem hσ) (C_mem hz) (C_mem hz') hM hC eM hQ (eta_eq σ)
  exact ⟨H, hH, by simpa only [E, map_add, cn] using e⟩

end Cone
/-! ### Two variables: Krawtchouk numbers -/

/-- Krawtchouk numbers: the coefficient of `s ^ j` in `(1 - s) ^ i (1 + s) ^ (n - i)`. -/
noncomputable def kr (n i j : ℕ) : ℤ :=
  (((1 - Polynomial.X) ^ i * (1 + Polynomial.X) ^ (n - i) : Polynomial ℤ)).coeff j

lemma kr_zero (n i : ℕ) : kr n i 0 = 1 := by
  simp [kr, Polynomial.coeff_zero_eq_eval_zero]

lemma kr_up {n i : ℕ} (h : i ≤ n) (j : ℕ) : kr (n + 1) i (j + 1) = kr n i (j + 1) + kr n i j := by
  unfold kr
  rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ, ← mul_assoc, mul_add, mul_one,
    Polynomial.coeff_add, Polynomial.coeff_mul_X]

lemma kr_down (n i j : ℕ) : kr (n + 1) (i + 1) (j + 1) = kr n i (j + 1) - kr n i j := by
  unfold kr
  rw [show n + 1 - (i + 1) = n - i by omega, pow_succ, mul_right_comm, mul_sub, mul_one,
    Polynomial.coeff_sub, Polynomial.coeff_mul_X]

lemma kr_deg {n : ℕ} : ∀ {i j : ℕ}, i ≤ n → n < j → kr n i j = 0 := by
  induction n with
  | zero =>
    intro i j hi hj
    obtain rfl : i = 0 := by omega
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp [kr, Polynomial.coeff_one]
  | succ n ih =>
    intro i j hi hj
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    cases i with
    | zero => rw [kr_up (by omega), ih (by omega) (by omega), ih (by omega) (by omega)]; rfl
    | succ i => rw [kr_down, ih (by omega) (by omega), ih (by omega) (by omega)]; rfl

lemma kr_row (n : ℕ) : ∀ j, kr n 0 j = n.choose j := by
  induction n with
  | zero => intro j; cases j <;> simp [kr, Polynomial.coeff_one]
  | succ n ih =>
    intro j
    cases j with
    | zero => simp [kr_zero]
    | succ j => rw [kr_up (by omega), ih, ih, Nat.choose_succ_succ]; push_cast; ring

lemma kr_last (n : ℕ) : ∀ j, kr n n j = (-1) ^ j * n.choose j := by
  induction n with
  | zero => intro j; cases j <;> simp [kr, Polynomial.coeff_one]
  | succ n ih =>
    intro j
    cases j with
    | zero => simp [kr_zero]
    | succ j => rw [kr_down, ih, ih, Nat.choose_succ_succ]; push_cast; ring

lemma kr_top (n : ℕ) : ∀ i ≤ n, kr n i n = (-1) ^ i := by
  induction n with
  | zero => intro i hi; obtain rfl : i = 0 := by omega
            simp [kr]
  | succ n ih =>
    intro i hi
    cases i with
    | zero => rw [kr_row]; simp
    | succ i => rw [kr_down, ih i (by omega), kr_deg (by omega) (by omega)]; ring

lemma kr_symm (n : ℕ) : ∀ i j, (n.choose i : ℤ) * kr n i j = n.choose j * kr n j i := by
  have key : ∀ n i j, ((n + 1).choose (i + 1) : ℤ) * kr (n + 1) (i + 1) (j + 1) =
      n.choose i * kr n i (j + 1) - n.choose i * kr n i j
      + n.choose (i + 1) * kr n (i + 1) (j + 1) + n.choose (i + 1) * kr n (i + 1) j := by
    intro n i j
    have d := kr_down n i j
    rw [Nat.choose_succ_succ]; push_cast
    by_cases h : i + 1 ≤ n
    · have u := kr_up h j
      linear_combination (n.choose i : ℤ) * d + (n.choose (i + 1) : ℤ) * u
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < i + 1)]; push_cast
      linear_combination (n.choose i : ℤ) * d
  induction n with
  | zero =>
    intro i j
    cases i <;> cases j <;> simp [kr, Polynomial.coeff_one]
  | succ n ih =>
    intro i j
    cases i with
    | zero => simp [kr_row, kr_zero]
    | succ i =>
      cases j with
      | zero => simp [kr_row, kr_zero]
      | succ j =>
        rw [key, key]
        linear_combination ih i (j + 1) - ih i j + ih (i + 1) (j + 1) + ih (i + 1) j

/-- The coefficients for two variables; `0` outside the square. -/
noncomputable def c2 (n i j : ℕ) : ℤ := if i ≤ n ∧ j ≤ n then kr n i j * kr n j i else 0

lemma c2_symm (n i j : ℕ) : c2 n i j = c2 n j i := by
  unfold c2; simp only [and_comm, mul_comm]

lemma c2_nonneg (n i j : ℕ) : 0 ≤ c2 n i j := by
  unfold c2
  split_ifs with h
  · have hp : (0 : ℤ) < n.choose j := by exact_mod_cast Nat.choose_pos h.2
    have : (n.choose j : ℤ) * (kr n i j * kr n j i) = n.choose i * (kr n i j) ^ 2 := by
      linear_combination -kr n i j * kr_symm n i j
    refine nonneg_of_mul_nonneg_right ?_ hp
    rw [this]; positivity
  · exact le_rfl

lemma c2_out {n i j : ℕ} (h : n < i ∨ n < j) : c2 n i j = 0 := by
  unfold c2; rw [if_neg (by omega)]

lemma c2_row (n j : ℕ) : c2 n 0 j = n.choose j := by
  by_cases h : j ≤ n
  · unfold c2; rw [if_pos ⟨by omega, h⟩, kr_row, kr_zero, mul_one]
  · rw [c2_out (by omega), Nat.choose_eq_zero_of_lt (by omega)]; rfl

lemma c2_last (n j : ℕ) : c2 n n j = n.choose j := by
  by_cases h : j ≤ n
  · unfold c2; rw [if_pos ⟨le_rfl, h⟩, kr_last, kr_top n j h]
    rw [mul_right_comm, ← pow_add, ← two_mul, pow_mul]; simp
  · rw [c2_out (by omega), Nat.choose_eq_zero_of_lt (by omega)]; rfl

lemma c2_rec (n i j : ℕ) : c2 (n + 2) (i + 1) (j + 1) + 4 * c2 n i j =
    c2 (n + 1) (i + 1) (j + 1) + c2 (n + 1) i (j + 1) + c2 (n + 1) (i + 1) j + c2 (n + 1) i j := by
  have edge : ∀ j, c2 (n + 2) (n + 1 + 1) (j + 1) + 4 * c2 n (n + 1) j =
      c2 (n + 1) (n + 1 + 1) (j + 1) + c2 (n + 1) (n + 1) (j + 1) + c2 (n + 1) (n + 1 + 1) j
        + c2 (n + 1) (n + 1) j := fun j => by
    rw [show n + 1 + 1 = n + 2 from rfl, c2_last, c2_out (n := n) (by omega),
      c2_out (n := n + 1) (i := n + 2) (by omega), c2_out (n := n + 1) (i := n + 2) (by omega),
      c2_last, c2_last, Nat.choose_succ_succ]
    push_cast; ring
  rcases lt_trichotomy i (n + 1) with hi | rfl | hi
  · rcases lt_trichotomy j (n + 1) with hj | rfl | hj
    · unfold c2
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
        if_pos (by omega), if_pos (by omega)]
      have hm : ∀ i j, i ≤ n → kr (n + 2) (i + 1) (j + 1) =
          kr (n + 1) i (j + 1) - kr (n + 1) i j := fun i j _ => kr_down _ _ _
      have h0 : ∀ i, i ≤ n → ∀ j, kr (n + 1) i j = kr n i j + if j = 0 then 0 else kr n i (j - 1) := by
        intro i hi j
        cases j with
        | zero => simp [kr_zero]
        | succ j => rw [kr_up hi]; simp
      have h1 : ∀ i j, kr (n + 1) (i + 1) j = kr n i j - if j = 0 then 0 else kr n i (j - 1) := by
        intro i j
        cases j with
        | zero => simp [kr_zero]
        | succ j => rw [kr_down]; simp
      rw [hm i j (by omega), hm j i (by omega), h1, h1, h1, h1, h0 i (by omega), h0 i (by omega),
        h0 j (by omega), h0 j (by omega)]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      ring
    · rw [c2_symm (n + 2), c2_symm n, c2_symm (n + 1) (i + 1), c2_symm (n + 1) i,
        c2_symm (n + 1) (i + 1), c2_symm (n + 1) i]
      linear_combination edge i
    · simp [c2_out, show n + 1 < j from hj, show n < j by omega, show n + 2 < j + 1 by omega,
        show n + 1 < j + 1 by omega]
  · exact edge j
  · simp [c2_out, show n + 1 < i from hi, show n < i by omega, show n + 2 < i + 1 by omega,
        show n + 1 < i + 1 by omega]

/-- Shifted sums over a square. -/
lemma sum_square {R : Type*} [CommRing R] (L : ℕ) (g : ℕ → ℕ → R) (m : ℕ → ℕ → R)
    (hg : ∀ i j, L ≤ i ∨ L ≤ j → g i j = 0) :
    ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
      g i j * (m i j + m i (j + 1) + m (i + 1) j + m (i + 1) (j + 1)) =
    g 0 0 * m 0 0 + ∑ j ∈ Finset.range L, (g 0 (j + 1) + g 0 j) * m 0 (j + 1)
    + ∑ i ∈ Finset.range L, (g (i + 1) 0 + g i 0) * m (i + 1) 0
    + ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
      (g (i + 1) (j + 1) + g i (j + 1) + g (i + 1) j + g i j) * m (i + 1) (j + 1) := by
  have one : ∀ (u v : ℕ → R), u L = 0 → ∑ i ∈ Finset.range L, u i * v i =
      u 0 * v 0 + ∑ i ∈ Finset.range L, u (i + 1) * v (i + 1) := fun u v hu => by
    have := Finset.sum_range_succ (fun i => u i * v i) L
    rw [Finset.sum_range_succ'] at this
    simp only [hu, zero_mul, add_zero] at this
    rw [← this, add_comm]
  have oneF : ∀ (F : ℕ → R), F L = 0 → ∑ i ∈ Finset.range L, F i =
      F 0 + ∑ i ∈ Finset.range L, F (i + 1) := fun F hF => by
    simpa using one F 1 hF
  have a1 : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, g i j * m i j =
      g 0 0 * m 0 0 + ∑ j ∈ Finset.range L, g 0 (j + 1) * m 0 (j + 1)
      + ∑ i ∈ Finset.range L, g (i + 1) 0 * m (i + 1) 0
      + ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, g (i + 1) (j + 1) * m (i + 1) (j + 1) := by
    have h : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, g (i + 1) j * m (i + 1) j =
        ∑ i ∈ Finset.range L, (g (i + 1) 0 * m (i + 1) 0
          + ∑ j ∈ Finset.range L, g (i + 1) (j + 1) * m (i + 1) (j + 1)) :=
      Finset.sum_congr rfl fun i _ => one _ _ (hg _ _ (by simp))
    rw [oneF (fun i => ∑ j ∈ Finset.range L, g i j * m i j) (by simp [hg]),
      one _ _ (hg _ _ (by simp)), h, Finset.sum_add_distrib]
    ring
  have a2 : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, g i j * m i (j + 1) =
      ∑ j ∈ Finset.range L, g 0 j * m 0 (j + 1)
      + ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, g (i + 1) j * m (i + 1) (j + 1) :=
    oneF (fun i => ∑ j ∈ Finset.range L, g i j * m i (j + 1)) (by simp [hg])
  have a3 : ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, g i j * m (i + 1) j =
      ∑ i ∈ Finset.range L, g i 0 * m (i + 1) 0
      + ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, g i (j + 1) * m (i + 1) (j + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => one _ _ (hg _ _ (by simp))
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [a1, a2, a3]; ring

section Two
variable {R : Type*} [CommRing R] {P : Subsemiring R}

/-- The monomial that belongs to `c2 n i j`. -/
def mon (x y : Rˣ) (n i j : ℕ) : R := ((x ^ ((n : ℤ) - i - j) * y ^ ((j : ℤ) - i) : Rˣ) : R)

noncomputable def p2 (x y : Rˣ) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), (c2 n i j : R) * mon x y n i j

lemma mon_mem {x y : Rˣ} (hx : (x : R) ∈ P) (hx' : ((x⁻¹ : Rˣ) : R) ∈ P) (hy : (y : R) ∈ P)
    (hy' : ((y⁻¹ : Rˣ) : R) ∈ P) (n i j : ℕ) : mon x y n i j ∈ P := by
  have z : ∀ {u : Rˣ}, (u : R) ∈ P → ((u⁻¹ : Rˣ) : R) ∈ P → ∀ m : ℤ, ((u ^ m : Rˣ) : R) ∈ P := by
    intro u h h' m
    cases m with
    | ofNat m => simpa using P.pow_mem h m
    | negSucc m => rw [zpow_negSucc, ← inv_pow]; simpa using P.pow_mem h' (m + 1)
  unfold mon; rw [Units.val_mul]
  exact P.mul_mem (z hx hx' _) (z hy hy' _)

lemma p2_mem {x y : Rˣ} (hx : (x : R) ∈ P) (hx' : ((x⁻¹ : Rˣ) : R) ∈ P) (hy : (y : R) ∈ P)
    (hy' : ((y⁻¹ : Rˣ) : R) ∈ P) (n : ℕ) : p2 x y n ∈ P := by
  refine P.sum_mem fun i _ => P.sum_mem fun j _ => P.mul_mem ?_ (mon_mem hx hx' hy hy' _ _ _)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (c2_nonneg n i j)
  rw [hm]; simp

lemma p2_eq (x y : Rˣ) {n L : ℕ} (h : n + 1 ≤ L) (n' : ℕ) (e : n' = n) :
    p2 x y n = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, (c2 n i j : R) * mon x y n' i j := by
  subst e
  unfold p2
  have hs : Finset.range (n' + 1) ⊆ Finset.range L := Finset.range_subset_range.2 h
  rw [← Finset.sum_subset hs fun i _ hi => Finset.sum_eq_zero fun j _ => by
    rw [c2_out (Or.inl (by simpa using hi))]; simp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_subset hs fun j _ hj => ?_
  rw [c2_out (Or.inr (by simpa using hj))]; simp

lemma p2_rec (x y : Rˣ) (n : ℕ) : p2 x y (n + 2) + 4 * p2 x y n =
    ((x : R) + ((x⁻¹ : Rˣ) : R) + ((y : R) + ((y⁻¹ : Rˣ) : R))) * p2 x y (n + 1) := by
  have hm : ∀ i j, ((x : R) + ((x⁻¹ : Rˣ) : R) + ((y : R) + ((y⁻¹ : Rˣ) : R))) * mon x y (n + 1) i j =
      mon x y (n + 2) i j + mon x y (n + 2) i (j + 1) + mon x y (n + 2) (i + 1) j
        + mon x y (n + 2) (i + 1) (j + 1) := by
    intro i j
    simp only [mon, add_mul, ← Units.val_mul]
    have e1 : x * (x ^ (((n + 1 : ℕ) : ℤ) - i - j) * y ^ ((j : ℤ) - i)) =
        x ^ (((n + 2 : ℕ) : ℤ) - i - j) * y ^ ((j : ℤ) - i) := by
      rw [← mul_assoc, ← zpow_one_add]; congr 2; push_cast; ring
    have e2 : y * (x ^ (((n + 1 : ℕ) : ℤ) - i - j) * y ^ ((j : ℤ) - i)) =
        x ^ (((n + 2 : ℕ) : ℤ) - i - (j + 1 : ℕ)) * y ^ (((j + 1 : ℕ) : ℤ) - i) := by
      rw [mul_left_comm, ← zpow_one_add]; congr 2 <;> · push_cast; ring
    have e3 : y⁻¹ * (x ^ (((n + 1 : ℕ) : ℤ) - i - j) * y ^ ((j : ℤ) - i)) =
        x ^ (((n + 2 : ℕ) : ℤ) - (i + 1 : ℕ) - j) * y ^ ((j : ℤ) - (i + 1 : ℕ)) := by
      rw [mul_left_comm, ← zpow_neg_one, ← zpow_add]; congr 2 <;> · push_cast; ring
    have e4 : x⁻¹ * (x ^ (((n + 1 : ℕ) : ℤ) - i - j) * y ^ ((j : ℤ) - i)) =
        x ^ (((n + 2 : ℕ) : ℤ) - (i + 1 : ℕ) - (j + 1 : ℕ))
          * y ^ (((j + 1 : ℕ) : ℤ) - (i + 1 : ℕ)) := by
      rw [← mul_assoc, ← zpow_neg_one, ← zpow_add]; congr 2 <;> · push_cast; ring
    rw [e1, e2, e3, e4]; ring
  have h1 : ((x : R) + ((x⁻¹ : Rˣ) : R) + ((y : R) + ((y⁻¹ : Rˣ) : R))) * p2 x y (n + 1) =
      ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2), (c2 (n + 1) i j : R) *
        (mon x y (n + 2) i j + mon x y (n + 2) i (j + 1) + mon x y (n + 2) (i + 1) j
          + mon x y (n + 2) (i + 1) (j + 1)) := by
    unfold p2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hm]; ring
  have h2 : p2 x y n = ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
      (c2 n i j : R) * mon x y (n + 2) (i + 1) (j + 1) := by
    rw [p2_eq x y (show n + 1 ≤ n + 2 by omega) n rfl]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold mon; congr 4 <;> · push_cast; ring
  rw [h1, sum_square _ _ _ fun i j h => by rw [c2_out (by omega)]; simp, h2]
  unfold p2
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => (c2 (n + 2) 0 j : R) * _)]
  simp only [Finset.sum_range_succ' (fun j => (c2 (n + 2) (_ + 1) j : R) * _),
    Finset.sum_add_distrib]
  have r0 : ∀ j, (c2 (n + 2) 0 (j + 1) : R) = c2 (n + 1) 0 (j + 1) + c2 (n + 1) 0 j := fun j => by
    simp only [c2_row, Nat.choose_succ_succ (n + 1)]; push_cast; ring
  have r1 : ∀ j, (c2 (n + 2) (j + 1) 0 : R) = c2 (n + 1) (j + 1) 0 + c2 (n + 1) j 0 := fun j => by
    rw [c2_symm, r0, c2_symm (n + 1) 0, c2_symm (n + 1) 0]
  have r2 : ∀ i j, (c2 (n + 2) (i + 1) (j + 1) : R) = c2 (n + 1) (i + 1) (j + 1)
      + c2 (n + 1) i (j + 1) + c2 (n + 1) (i + 1) j + c2 (n + 1) i j - 4 * c2 n i j := fun i j => by
    have := congrArg (Int.cast : ℤ → R) (c2_rec n i j)
    push_cast at this
    linear_combination this
  have r3 : (c2 (n + 2) 0 0 : R) = c2 (n + 1) 0 0 := by simp [c2_row]
  simp only [r0, r1, r2, r3, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- Two variables. -/
lemma goodU_two {x y : Rˣ} (hx : (x : R) ∈ P) (hx' : ((x⁻¹ : Rˣ) : R) ∈ P) (hy : (y : R) ∈ P)
    (hy' : ((y⁻¹ : Rˣ) : R) ∈ P) :
    GoodU P ((x : R) + ((x⁻¹ : Rˣ) : R) + ((y : R) + ((y⁻¹ : Rˣ) : R))) 4 := by
  refine ⟨mk (p2 x y), fun n => by simpa using p2_mem hx hx' hy hy' n, ?_⟩
  have q0 : p2 x y 0 = 1 := by simp [p2, c2_row, mon]
  have q1 : p2 x y 1 = (x : R) + ((x⁻¹ : Rˣ) : R) + ((y : R) + ((y⁻¹ : Rˣ) : R)) := by
    have t : c2 1 1 0 = 1 := by rw [c2_symm, c2_row]; rfl
    simp [p2, Finset.sum_range_succ, c2_row, c2_last, t, mon]; ring
  have hrec := p2_rec x y
  generalize (x : R) + ((x⁻¹ : Rˣ) : R) + ((y : R) + ((y⁻¹ : Rˣ) : R)) = σ at *
  have e : mk (p2 x y) * E σ 4 = mk (p2 x y) - X * (C σ * mk (p2 x y))
      + X ^ 2 * (C 4 * mk (p2 x y)) := by
    unfold E; ring
  rw [e]
  ext n
  match n with
  | 0 => simp [q0]
  | 1 =>
    rw [map_add, map_sub, coeff_X_pow_mul', show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
      coeff_C_mul]
    simp [q0, q1, coeff_one]
  | n + 2 =>
    rw [map_add, map_sub, coeff_X_pow_mul, show n + 2 = (n + 1) + 1 from rfl, coeff_succ_X_mul,
      coeff_C_mul, coeff_C_mul]
    simp only [coeff_mk, coeff_one]
    have : p2 x y (n + 2) + 4 * p2 x y n = σ * p2 x y (n + 1) := hrec n
    simp; linear_combination this

end Two

/-! ### All numbers of variables -/

section Many
variable {R : Type*} [CommRing R] {P : Subsemiring R} {ι : Type*} [DecidableEq ι]

/-- `x + 1/x`. -/
def pm (u : Rˣ) : R := (u : R) + ((u⁻¹ : Rˣ) : R)

lemma goodT_sum {u : ι → Rˣ} (h : ∀ i, (u i : R) ∈ P) (h' : ∀ i, (((u i)⁻¹ : Rˣ) : R) ∈ P)
    (s : Finset ι) : GoodT P (∑ i ∈ s, pm (u i)) (s.card : R) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, (PP P).one_mem, by simp [E], by simp [(PP P).zero_mem]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_comm (s.card : R)]
    exact (goodT_one (h a) (h' a) (by simp)).glue ih

lemma goodU_three' {x y z : Rˣ} (hx : (x : R) ∈ P) (hx' : ((x⁻¹ : Rˣ) : R) ∈ P) (hy : (y : R) ∈ P)
    (hy' : ((y⁻¹ : Rˣ) : R) ∈ P) (hz : (z : R) ∈ P) (hz' : ((z⁻¹ : Rˣ) : R) ∈ P) :
    GoodU P (pm x + pm y + pm z) 6 := by
  have h := goodU_two hx hx' hy hy'
  have ex : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := by simp
  have ey : (y : R) * ((y⁻¹ : Rˣ) : R) = 1 := by simp
  have ez : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := by simp
  unfold pm
  generalize (x : R) = a at *
  generalize ((x⁻¹ : Rˣ) : R) = a' at *
  generalize (y : R) = b at *
  generalize ((y⁻¹ : Rˣ) : R) = b' at *
  have num : ∀ n : ℕ, [n.AtLeastTwo] → (OfNat.ofNat n : R) ∈ P := fun n _ => by
    rw [← Nat.cast_ofNat]; exact natCast_mem _ _
  -- `p m = x^m + x^(-m)`
  have f1 : (a + a') * (a + a') = (a ^ 2 + a' ^ 2) + 2 := by linear_combination 2 * ex
  have f2 : (a + a') * (a ^ 2 + a' ^ 2) = (a ^ 3 + a' ^ 3) + (a + a') := by
    linear_combination (a + a') * ex
  have f3 : (a + a') * (a ^ 3 + a' ^ 3) = (a ^ 4 + a' ^ 4) + (a ^ 2 + a' ^ 2) := by
    linear_combination (a ^ 2 + a' ^ 2) * ex
  have g1 : (b + b') * (b + b') = (b ^ 2 + b' ^ 2) + 2 := by linear_combination 2 * ey
  have g2 : (b + b') * (b ^ 2 + b' ^ 2) = (b ^ 3 + b' ^ 3) + (b + b') := by
    linear_combination (b + b') * ey
  have g3 : (b + b') * (b ^ 3 + b' ^ 3) = (b ^ 4 + b' ^ 4) + (b ^ 2 + b' ^ 2) := by
    linear_combination (b ^ 2 + b' ^ 2) * ey
  have m1 : a + a' ∈ P := P.add_mem hx hx'
  have m2 : a ^ 2 + a' ^ 2 ∈ P := P.add_mem (P.pow_mem hx _) (P.pow_mem hx' _)
  have m3 : a ^ 3 + a' ^ 3 ∈ P := P.add_mem (P.pow_mem hx _) (P.pow_mem hx' _)
  have m4 : a ^ 4 + a' ^ 4 ∈ P := P.add_mem (P.pow_mem hx _) (P.pow_mem hx' _)
  have n1 : b + b' ∈ P := P.add_mem hy hy'
  have n2 : b ^ 2 + b' ^ 2 ∈ P := P.add_mem (P.pow_mem hy _) (P.pow_mem hy' _)
  have n3 : b ^ 3 + b' ^ 3 ∈ P := P.add_mem (P.pow_mem hy _) (P.pow_mem hy' _)
  have n4 : b ^ 4 + b' ^ 4 ∈ P := P.add_mem (P.pow_mem hy _) (P.pow_mem hy' _)
  refine goodU_three (P.add_mem m1 n1) hz hz' ez ?_ ?_ ?_ h
  all_goals
    generalize a ^ 4 + a' ^ 4 = p4 at *
    generalize a ^ 3 + a' ^ 3 = p3 at *
    generalize a ^ 2 + a' ^ 2 = p2 at *
    generalize a + a' = p at *
    generalize b ^ 4 + b' ^ 4 = q4 at *
    generalize b ^ 3 + b' ^ 3 = q3 at *
    generalize b ^ 2 + b' ^ 2 = q2 at *
    generalize b + b' = q at *
  · have : (p + q) ^ 2 - 4 = p2 + q2 + 2 * p * q := by linear_combination f1 + g1
    rw [this]
    exact P.add_mem (P.add_mem m2 n2) (P.mul_mem (P.mul_mem (num 2) m1) n1)
  · have : (p + q) ^ 3 - 9 * (p + q) = p3 + q3 + 3 * p2 * q + 3 * p * q2 := by
      linear_combination p * f1 + f2 + q * g1 + g2 + 3 * q * f1 + 3 * p * g1
    rw [this]
    exact P.add_mem (P.add_mem (P.add_mem m3 n3) (P.mul_mem (P.mul_mem (num 3) m2) n1))
      (P.mul_mem (P.mul_mem (num 3) m1) n2)
  · have : (p + q) ^ 4 - 10 * (p + q) ^ 2 + 4 = p4 + q4 + 6 * p2 + 6 * q2 + 4 * p * q
        + 4 * p3 * q + 4 * p * q3 + 6 * p2 * q2 := by
      linear_combination p ^ 2 * f1 + p * f2 + f3 + 3 * f1 + q ^ 2 * g1 + q * g2 + g3 + 3 * g1
        + 4 * p * q * f1 + 4 * q * f2 + 4 * p * q * g1 + 4 * p * g2 + 6 * q ^ 2 * f1
        + 6 * (p2 + 2) * g1 - 10 * f1 - 10 * g1
    rw [this]
    exact P.add_mem (P.add_mem (P.add_mem (P.add_mem (P.add_mem (P.add_mem (P.add_mem m4 n4)
      (P.mul_mem (num 6) m2)) (P.mul_mem (num 6) n2)) (P.mul_mem (P.mul_mem (num 4) m1) n1))
      (P.mul_mem (P.mul_mem (num 4) m3) n1)) (P.mul_mem (P.mul_mem (num 4) m1) n3))
      (P.mul_mem (P.mul_mem (num 6) m2) n2)

lemma goodU_sum {u : ι → Rˣ} (h : ∀ i, (u i : R) ∈ P) (h' : ∀ i, (((u i)⁻¹ : Rˣ) : R) ∈ P)
    (n : ℕ) : ∀ s : Finset ι, s.card = n + 2 → GoodU P (∑ i ∈ s, pm (u i)) (2 * (n + 2 : ℕ) : R) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro s hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
    rw [Finset.sum_pair hab]
    have h2 := goodU_two (h a) (h' a) (h b) (h' b)
    rwa [show (4 : R) = 2 * ((0 + 2 : ℕ) : R) by push_cast; norm_num] at h2
  | one =>
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hs
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ← add_assoc]
    convert goodU_three' (h a) (h' a) (h b) (h' b) (h c) (h' c) using 1
    push_cast; norm_num
  | more n ih _ =>
    intro s hs
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show 2 ≤ s.card by omega)
    rw [← Finset.sum_sdiff hts]
    have h1 := ih (s \ t) (by rw [Finset.card_sdiff_of_subset hts]; omega)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 ht
    rw [Finset.sum_pair hab]
    have h2 := h1.glue (goodU_two (h a) (h' a) (h b) (h' b))
    rwa [show (2 * ((n + 2 : ℕ) : R) + 4) = 2 * ((n + 2 + 2 : ℕ) : R) by push_cast; ring] at h2

end Many

/-! ### Chebyshev polynomials -/

section Cheb
open Polynomial.Chebyshev (T U)
variable {R : Type*} [CommRing R] [Algebra ℝ R] {P : Subsemiring R}

omit [Algebra ℝ R] in
lemma coeff_rec {S w : R} {H : R⟦X⟧} (h : H * E S w = 1) (n : ℕ) :
    coeff (n + 2) H = S * coeff (n + 1) H - w * coeff n H := by
  have e : H = 1 + X * (C S * H) - X ^ 2 * (C w * H) := by
    unfold E at h; linear_combination h
  conv_lhs => rw [e]
  rw [map_sub, map_add, coeff_X_pow_mul, show n + 2 = (n + 1) + 1 from rfl, coeff_succ_X_mul,
    coeff_C_mul, coeff_C_mul]
  simp [coeff_one]

omit [Algebra ℝ R] in
lemma coeff_one' {S w : R} {H : R⟦X⟧} (h : H * E S w = 1) : coeff 1 H = S := by
  have e : H = 1 + X * (C S * H) - X ^ 2 * (C w * H) := by
    unfold E at h; linear_combination h
  rw [e, map_sub, map_add, coeff_X_pow_mul', show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
    coeff_C_mul, const_inv h]
  simp [coeff_one]

lemma coeff_eq_U {Y l : R} {H : R⟦X⟧} (h : H * E (2 * l * Y) (l ^ 2) = 1) (n : ℕ) :
    coeff n H = l ^ n * Polynomial.aeval Y (U ℝ n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using const_inv h
  | one => rw [coeff_one' h]; simp [map_ofNat]; ring
  | more n h0 h1 =>
    rw [coeff_rec h, h0, h1]
    push_cast
    rw [Polynomial.Chebyshev.U_add_two]
    simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X]; ring

lemma U_mem {Y l m : R} (hm : m ∈ P) (hlm : l * m = 1) (h : GoodU P (2 * l * Y) (l ^ 2)) (n : ℕ) :
    Polynomial.aeval Y (U ℝ n) ∈ P := by
  obtain ⟨H, hH, e⟩ := h
  have := P.mul_mem (P.pow_mem hm n) (hH n)
  rwa [coeff_eq_U e, ← mul_assoc, ← mul_pow, mul_comm m, hlm, one_pow, one_mul] at this

lemma T_mem {Y l m t : R} (hm : m ∈ P) (hlm : l * m = 1) (ht : t ∈ P) (ht2 : t * 2 = 1)
    (h : GoodT P (2 * l * Y) (l ^ 2)) (n : ℕ) : Polynomial.aeval Y (T ℝ n) ∈ P := by
  obtain ⟨H, hH, e, hN⟩ := h
  have e' : (C (2 * l * Y) * X - 2 * C (l ^ 2) * X ^ 2) * H =
      X * (C (2 * l * Y) * H) - X ^ 2 * (C (2 * l ^ 2) * H) := by
    rw [show (C (2 * l ^ 2) : R⟦X⟧) = 2 * C (l ^ 2) by rw [map_mul, map_ofNat]]; ring
  rw [e'] at hN
  match n with
  | 0 => simp [P.one_mem]
  | 1 =>
    have := P.mul_mem (P.mul_mem hm ht) (hN 1)
    have b1 : ∀ f : R⟦X⟧, coeff 1 (X * f) = coeff 0 f := fun f => coeff_succ_X_mul 0 f
    have b2 : ∀ f : R⟦X⟧, coeff 1 (X ^ 2 * f) = 0 := fun f => by rw [coeff_X_pow_mul']; simp
    rw [map_sub, b1, b2, coeff_C_mul, const_inv e] at this
    have k : m * t * (2 * l * Y * 1 - 0) = Y := by
      linear_combination m * l * Y * ht2 + Y * hlm
    rw [k] at this
    simpa using this
  | n + 2 =>
    have := P.mul_mem (P.mul_mem (P.pow_mem hm (n + 2)) ht) (hN (n + 2))
    rw [map_sub, coeff_X_pow_mul, show n + 2 = (n + 1) + 1 from rfl, coeff_succ_X_mul,
      coeff_C_mul, coeff_C_mul] at this
    have r := coeff_rec e n
    have d := congrArg (Polynomial.aeval Y) (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ (n : ℤ))
    rw [map_mul, map_sub, map_ofNat] at d
    have a0 := coeff_eq_U e n
    have a2 := coeff_eq_U e (n + 2)
    push_cast at a2 ⊢
    have lm : l ^ (n + 2) * m ^ (n + 2) = 1 := by rw [← mul_pow, hlm, one_pow]
    convert this using 1
    generalize Polynomial.aeval Y (T ℝ ((n : ℤ) + 2)) = T2 at *
    generalize Polynomial.aeval Y (U ℝ ((n : ℤ) + 2)) = U2 at *
    generalize Polynomial.aeval Y (U ℝ (n : ℤ)) = U0 at *
    linear_combination -T2 * ht2 + t * d - t * (U2 - U0) * lm - t * m ^ (n + 2) * a2
      + t * m ^ (n + 2) * l ^ 2 * a0 + t * m ^ (n + 2) * r

end Cheb

/-! ### Laurent polynomials in `k` variables -/

section Main
open Polynomial.Chebyshev (T U)
open AddMonoidAlgebra (single)

/-- Laurent polynomials with real coefficients in `k` variables. The coefficient of the monomial
`x₁ ^ e₁ ⋯ x_k ^ e_k` in `f` is `f.coeff e`. -/
abbrev Laurent (k : ℕ) := AddMonoidAlgebra ℝ (Fin k → ℤ)

/-- The variable `x_i`. -/
noncomputable def x {k : ℕ} (i : Fin k) : Laurent k := single (Pi.single i 1) 1

/-- The inverse `1 / x_i`; see `x_mul_xinv`. -/
noncomputable def xinv {k : ℕ} (i : Fin k) : Laurent k := single (Pi.single i (-1)) 1

lemma x_mul_xinv {k : ℕ} (i : Fin k) : x i * xinv i = 1 := by
  rw [x, xinv, AddMonoidAlgebra.single_mul_single, ← Pi.single_add]
  simp [AddMonoidAlgebra.one_def]

/-- `(c / (2k)) ∑ (x_i + 1/x_i)`. -/
noncomputable def arg (k : ℕ) (c : ℝ) : Laurent k := (c / (2 * k)) • ∑ i, (x i + xinv i)

/-- `R_n(c; x₁, …, x_k) = T_n((c / (2k)) ∑ (x_i + 1/x_i))`. -/
noncomputable def Rn (k : ℕ) (c : ℝ) (n : ℕ) : Laurent k := Polynomial.aeval (arg k c) (T ℝ n)

/-- `S_n(c; x₁, …, x_k) = U_n((c / (2k)) ∑ (x_i + 1/x_i))`. -/
noncomputable def Sn (k : ℕ) (c : ℝ) (n : ℕ) : Laurent k := Polynomial.aeval (arg k c) (U ℝ n)

/-- Laurent polynomials with nonnegative coefficients. -/
def cone (k : ℕ) : Subsemiring (Laurent k) where
  carrier := {f | ∀ e, 0 ≤ f.coeff e}
  mul_mem' {f g} hf hg e := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    dsimp only
    split_ifs
    exacts [mul_nonneg (hf _) (hg _), le_rfl]
  one_mem' e := by
    classical
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  add_mem' {f g} hf hg e := by
    rw [AddMonoidAlgebra.coeff_add]; exact add_nonneg (hf e) (hg e)
  zero_mem' e := by simp

lemma single_mem {k : ℕ} (e : Fin k → ℤ) {a : ℝ} (ha : 0 ≤ a) : single e a ∈ cone k := fun e' => by
  classical
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  exacts [ha, le_rfl]

lemma alg_mem {k : ℕ} {a : ℝ} (ha : 0 ≤ a) : algebraMap ℝ (Laurent k) a ∈ cone k := by
  simpa using single_mem (0 : Fin k → ℤ) ha

/-- `x_i` as a unit. -/
noncomputable def xu {k : ℕ} (i : Fin k) : (Laurent k)ˣ :=
  ⟨x i, xinv i, x_mul_xinv i, by rw [mul_comm, x_mul_xinv]⟩

lemma arg_eq {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∑ i : Fin k, pm (xu i) = 2 * algebraMap ℝ (Laurent k) (k / c) * arg k c := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have : arg k c = algebraMap ℝ (Laurent k) (c / (2 * k)) * ∑ i, (x i + xinv i) := by
    rw [arg, Algebra.smul_def]
  rw [this, ← mul_assoc, ← map_ofNat (algebraMap ℝ (Laurent k)) 2, ← map_mul, ← map_mul,
    show (OfNat.ofNat 2 : ℝ) * (k / c) * (c / (2 * k)) = 1 by field_simp, map_one, one_mul]
  rfl

lemma xu_mem {k : ℕ} (i : Fin k) : ((xu i : (Laurent k)ˣ) : Laurent k) ∈ cone k :=
  single_mem _ zero_le_one

lemma xu_mem' {k : ℕ} (i : Fin k) : (((xu i)⁻¹ : (Laurent k)ˣ) : Laurent k) ∈ cone k :=
  single_mem _ zero_le_one

theorem Rn_nonneg {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : √k ≤ c) (n : ℕ) (e : Fin k → ℤ) :
    0 ≤ (Rn k c n).coeff e := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hc0 : 0 < c := lt_of_lt_of_le (Real.sqrt_pos.2 hk0) hc
  have hsq : (k : ℝ) ≤ c ^ 2 := (Real.sqrt_le_left hc0.le).1 hc
  have h := goodT_sum (P := cone k) (u := xu) xu_mem xu_mem' Finset.univ
  rw [Finset.card_univ, Fintype.card_fin, arg_eq hk hc0] at h
  set A := algebraMap ℝ (Laurent k)
  have hd : (0 : ℝ) ≤ k - (k / c) ^ 2 := by
    rw [div_pow, sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have e1 : (k : Laurent k) = A (k / c) ^ 2 + A (k - (k / c) ^ 2) := by
    rw [← map_pow, ← map_add, add_sub_cancel, map_natCast]
  rw [e1] at h
  refine T_mem (l := A (k / c)) (m := A (c / k)) (t := A (1 / 2)) (alg_mem (by positivity)) ?_
    (alg_mem (by norm_num)) ?_ (h.lower (alg_mem hd)) n e
  · rw [← map_mul, show (k : ℝ) / c * (c / k) = 1 by field_simp, map_one]
  · rw [← map_ofNat A 2, ← map_mul, show (1 / 2 : ℝ) * OfNat.ofNat 2 = 1 by norm_num, map_one]

lemma Sn_nonneg_aux {k : ℕ} (hk : 1 ≤ k) {c w : ℝ} (hc0 : 0 < c) (hw : (k / c) ^ 2 ≤ w)
    (h : GoodU (cone k) (∑ i : Fin k, pm (xu i)) (algebraMap ℝ (Laurent k) w)) (n : ℕ)
    (e : Fin k → ℤ) : 0 ≤ (Sn k c n).coeff e := by
  have hk0 : (0 : ℝ) < k := by positivity
  rw [arg_eq hk hc0] at h
  set A := algebraMap ℝ (Laurent k)
  have e1 : A w = A (k / c) ^ 2 + A (w - (k / c) ^ 2) := by
    rw [← map_pow, ← map_add, add_sub_cancel]
  rw [e1] at h
  refine U_mem (l := A (k / c)) (m := A (c / k)) (alg_mem (by positivity)) ?_
    (h.lower (alg_mem (sub_nonneg.2 hw))) n e
  rw [← map_mul, show (k : ℝ) / c * (c / k) = 1 by field_simp, map_one]

theorem Sn_nonneg {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : √(k / 2) ≤ c) (n : ℕ) (e : Fin k → ℤ) :
    0 ≤ (Sn k c n).coeff e := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hc0 : 0 < c := lt_of_lt_of_le (Real.sqrt_pos.2 (by positivity)) hc
  have hsq : (k : ℝ) / 2 ≤ c ^ 2 := (Real.sqrt_le_left hc0.le).1 hc
  refine Sn_nonneg_aux (w := 2 * k) (by omega) hc0 ?_ ?_ n e
  · rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
  · have h := goodU_sum (P := cone k) (u := xu) xu_mem xu_mem' (k - 2) Finset.univ
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    rw [show k - 2 + 2 = k by omega] at h
    rw [map_mul, map_ofNat, map_natCast]
    exact h

theorem Sn_nonneg_one {c : ℝ} (hc : 1 ≤ c) (n : ℕ) (e : Fin 1 → ℤ) : 0 ≤ (Sn 1 c n).coeff e := by
  refine Sn_nonneg_aux (w := 1) le_rfl (by linarith) ?_ ?_ n e
  · have : (((1 : ℕ) : ℝ) / c) ≤ 1 := by rw [Nat.cast_one, div_le_one (by linarith)]; exact hc
    have h0 : 0 ≤ ((1 : ℕ) : ℝ) / c := by positivity
    nlinarith
  · obtain ⟨H, hH, e, -⟩ := goodT_sum (P := cone 1) (u := xu) xu_mem xu_mem' Finset.univ
    rw [map_one]
    exact ⟨H, hH, by simpa using e⟩

/-! #### Necessity -/

lemma sq_const {k : ℕ} : ((∑ i : Fin k, (x i + xinv i)) ^ 2).coeff 0 = 2 * k := by
  classical
  have ne : ∀ (i j : Fin k) (a b : ℤ), a ≠ 0 → (Pi.single i a + Pi.single j b = (0 : Fin k → ℤ) ↔
      i = j ∧ a + b = 0) := by
    intro i j a b ha
    constructor
    · intro h
      have h1 := congrFun h i
      by_cases hij : i = j
      · subst hij; exact ⟨rfl, by simpa using h1⟩
      · simp [Pi.single_apply, hij] at h1; exact absurd h1 ha
    · rintro ⟨rfl, h⟩; rw [← Pi.single_add, h, Pi.single_zero]
  have t : ∀ i j : Fin k, ((x i + xinv i) * (x j + xinv j)).coeff 0 = if i = j then 2 else 0 := by
    intro i j
    simp only [x, xinv, mul_add, add_mul, AddMonoidAlgebra.single_mul_single, mul_one,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    simp only [ne _ _ _ _ (one_ne_zero), ne _ _ (-1) _ (by norm_num)]
    split_ifs <;> simp_all; norm_num
  rw [pow_two, Finset.sum_mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, t]
  simp; ring

lemma arg_sq_const {k : ℕ} (hk : 1 ≤ k) (c : ℝ) : ((arg k c) ^ 2).coeff 0 = c ^ 2 / (2 * k) := by
  have hk0 : (0 : ℝ) < k := by positivity
  rw [arg, smul_pow, AddMonoidAlgebra.coeff_smul_apply, sq_const, smul_eq_mul]
  field_simp

/-- The constant coefficient of `R_2` is `c² / k - 1`. -/
theorem R_two_const {k : ℕ} (hk : 1 ≤ k) (c : ℝ) : (Rn k c 2).coeff 0 = c ^ 2 / k - 1 := by
  have : Rn k c 2 = (2 : ℝ) • (arg k c) ^ 2 - 1 := by
    change Polynomial.aeval (arg k c) (T ℝ 2) = _
    rw [Polynomial.Chebyshev.T_two, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, map_one,
      Algebra.smul_def, map_ofNat]
  rw [this, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul_apply,
    arg_sq_const hk, AddMonoidAlgebra.coeff_one_zero, smul_eq_mul]
  field_simp

/-- The constant coefficient of `S_2` is `2 c² / k - 1`. -/
theorem S_two_const {k : ℕ} (hk : 1 ≤ k) (c : ℝ) : (Sn k c 2).coeff 0 = 2 * c ^ 2 / k - 1 := by
  have : Sn k c 2 = (4 : ℝ) • (arg k c) ^ 2 - 1 := by
    change Polynomial.aeval (arg k c) (U ℝ 2) = _
    rw [Polynomial.Chebyshev.U_two, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, map_one,
      Algebra.smul_def, map_ofNat]
  rw [this, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul_apply,
    arg_sq_const hk, AddMonoidAlgebra.coeff_one_zero, smul_eq_mul]
  field_simp; ring

/-- The sum of the coefficients. -/
noncomputable def total (k : ℕ) : Laurent k →ₐ[ℝ] ℝ := AddMonoidAlgebra.lift ℝ ℝ (Fin k → ℤ) 1

lemma total_nonneg {k : ℕ} {f : Laurent k} (h : ∀ e, 0 ≤ f.coeff e) : 0 ≤ total k f := by
  rw [total, AddMonoidAlgebra.lift_apply]
  exact Finset.sum_nonneg fun e _ => by simpa using h e

lemma total_arg {k : ℕ} (hk : 1 ≤ k) (c : ℝ) : total k (arg k c) = c := by
  have hk0 : (0 : ℝ) < k := by positivity
  simp [total, arg, x, xinv]
  field_simp; norm_num

lemma c_nonneg_R {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (h : ∀ n e, 0 ≤ (Rn k c n).coeff e) : 0 ≤ c := by
  have := total_nonneg (h 1)
  simpa [Rn, total_arg hk] using this

lemma c_nonneg_S {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (h : ∀ n e, 0 ≤ (Sn k c n).coeff e) : 0 ≤ c := by
  have := total_nonneg (h 1)
  have e : Sn k c 1 = 2 * arg k c := by
    change Polynomial.aeval (arg k c) (U ℝ 1) = _
    rw [Polynomial.Chebyshev.U_one, map_mul, map_ofNat, Polynomial.aeval_X]
  rw [e, map_mul, map_ofNat, total_arg hk] at this
  linarith

/-- **Theorem, first kind.** All coefficients of all `R_n(c; x₁, …, x_k)` are nonnegative if and
only if `c ≥ √k`. -/
theorem Rn_nonneg_iff {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    (∀ n e, 0 ≤ (Rn k c n).coeff e) ↔ √k ≤ c := by
  refine ⟨fun h => ?_, fun h n e => Rn_nonneg hk h n e⟩
  have hk0 : (0 : ℝ) < k := by positivity
  have h2 := h 2 0
  rw [R_two_const hk, sub_nonneg, le_div_iff₀ hk0, one_mul] at h2
  exact (Real.sqrt_le_left (c_nonneg_R hk h)).2 h2

/-- **Theorem, second kind.** For `k ≥ 2` all coefficients of all `S_n(c; x₁, …, x_k)` are
nonnegative if and only if `c ≥ √(k/2)`. -/
theorem Sn_nonneg_iff {k : ℕ} (hk : 2 ≤ k) (c : ℝ) :
    (∀ n e, 0 ≤ (Sn k c n).coeff e) ↔ √(k / 2) ≤ c := by
  refine ⟨fun h => ?_, fun h n e => Sn_nonneg hk h n e⟩
  have hk0 : (0 : ℝ) < k := by positivity
  have h2 := h 2 0
  rw [S_two_const (by omega), sub_nonneg, le_div_iff₀ hk0, one_mul] at h2
  exact (Real.sqrt_le_left (c_nonneg_S (by omega) h)).2 (by linarith)

/-- One variable, second kind: the bound is `1` and not `√(1/2)`. -/
theorem Sn_nonneg_iff_one (c : ℝ) : (∀ n e, 0 ≤ (Sn 1 c n).coeff e) ↔ 1 ≤ c := by
  refine ⟨fun h => ?_, fun h n e => Sn_nonneg_one h n e⟩
  by_contra hc
  push Not at hc
  have h0 := c_nonneg_S le_rfl h
  have hU : ∀ n : ℕ, 0 ≤ (U ℝ n).eval c := fun n => by
    have := total_nonneg (h n)
    rwa [Sn, ← Polynomial.aeval_algHom_apply, total_arg le_rfl, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id] at this
  set φ := Real.arccos c
  have hφ : 0 < φ := Real.arccos_pos.2 hc
  have hφ2 : φ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 h0
  have hcos : Real.cos φ = c := Real.cos_arccos (by linarith) hc.le
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have f1 := Nat.floor_le (show 0 ≤ Real.pi / φ by positivity)
  have f2 := Nat.lt_floor_add_one (Real.pi / φ)
  set n := ⌊Real.pi / φ⌋₊
  rw [le_div_iff₀ hφ] at f1
  rw [div_lt_iff₀ hφ] at f2
  have k1 := Polynomial.Chebyshev.U_real_cos φ n
  rw [hcos] at k1
  have k2 : Real.sin (((n : ℤ) + 1 : ℝ) * φ) < 0 := by
    have : Real.sin (((n : ℤ) + 1 : ℝ) * φ) = -Real.sin (((n : ℤ) + 1 : ℝ) * φ - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    rw [this, neg_lt_zero]
    push_cast
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by nlinarith)
  have k3 := mul_nonneg (hU n) hsin.le
  rw [k1] at k3
  linarith

/-- No bound `c ≥ A k ^ ε` with `ε < 1/2` is enough: for every such `A` and `ε` and all large `k`
the constant coefficient of `R_2` is negative at `c = A k ^ ε`. -/
theorem power_not_enough (A ε : ℝ) (hε : ε < 1 / 2) :
    ∀ᶠ k : ℕ in Filter.atTop, (Rn k (A * (k : ℝ) ^ ε) 2).coeff 0 < 0 := by
  have h1 : Filter.Tendsto (fun k : ℕ => A ^ 2 * (k : ℝ) ^ (-(1 - 2 * ε))) Filter.atTop
      (nhds (A ^ 2 * 0)) :=
    ((tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds one_pos), Filter.eventually_ge_atTop 1] with k hk hk1
  have hk0 : (0 : ℝ) < k := by positivity
  rw [R_two_const hk1, sub_neg, mul_pow, mul_div_assoc]
  have e : ((k : ℝ) ^ ε) ^ 2 / k = (k : ℝ) ^ (-(1 - 2 * ε)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, ← Real.rpow_sub_one hk0.ne']
    congr 1; push_cast; ring
  rw [e]; exact hk

end Main

end SymCheb

#print axioms SymCheb.Rn_nonneg_iff
#print axioms SymCheb.Sn_nonneg_iff
#print axioms SymCheb.Sn_nonneg_iff_one
#print axioms SymCheb.power_not_enough
#print axioms SymCheb.R_two_const
