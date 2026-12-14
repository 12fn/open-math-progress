import Mathlib

/-! # Ordered four squares with a square product

Partial results for A260625. The remaining exact assertion is stated
in FourSquares13.remaining_iff. Theorems dense_residual and no_bounded_lines
give a squarefree progression result and a restriction on linear formulas.
The finite certificates use 52 bits per row. The low four bytes encode
x, y, z and w. The high 20 bits encode the square root of the product.
-/

-- Three-square theorem from proofs/oeis-a260625.R1.H1.lean, ported there from proofs/oeis-a267534.lean.
namespace ThreeSquares

/-! Binary forms A x^2 + 2 B x y + C y^2 and their reduction. -/

/-- Value of the binary form at the vector (p, r). -/
def bA (A B C p r : ℤ) : ℤ := A * p ^ 2 + 2 * B * p * r + C * r ^ 2

/-- Value of the associated bilinear form at (p, r), (q, s). -/
def bB (A B C p q r s : ℤ) : ℤ := A * p * q + B * (p * s + q * r) + C * r * s

/-- The binary form is properly equivalent to a reduced one. -/
def BRed (A B C : ℤ) : Prop :=
  ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 0 < bA A B C p r ∧
    -bA A B C p r ≤ 2 * bB A B C p q r s ∧
    2 * bB A B C p q r s ≤ bA A B C p r ∧ bA A B C p r ≤ bA A B C q s

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L25-L42 (via LTS Wiki)
theorem BRed.comp {A B C A1 B1 C1 : ℤ} (p q r s : ℤ) (hd : p * s - q * r = 1)
    (hA : A1 = bA A B C p r) (hB : B1 = bB A B C p q r s) (hC : C1 = bA A B C q s)
    (h : BRed A1 B1 C1) : BRed A B C := by
  obtain ⟨p', q', r', s', hd', h1, h2, h3, h4⟩ := h
  have eA : bA A1 B1 C1 p' r' = bA A B C (p * p' + q * r') (r * p' + s * r') := by
    subst hA hB hC; simp only [bA, bB]; ring
  have eB : bB A1 B1 C1 p' q' r' s' =
      bB A B C (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
    subst hA hB hC; simp only [bA, bB]; ring
  have eC : bA A1 B1 C1 q' s' = bA A B C (p * q' + q * s') (r * q' + s * s') := by
    subst hA hB hC; simp only [bA, bB]; ring
  rw [eA] at h1 h2 h3 h4
  rw [eB] at h2 h3
  rw [eC] at h4
  refine ⟨_, _, _, _, ?_, h1, h2, h3, h4⟩
  have e : (p * p' + q * r') * (r * q' + s * s') - (p * q' + q * s') * (r * p' + s * r') =
      (p * s - q * r) * (p' * s' - q' * r') := by ring
  rw [e, hd, hd']; norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L44-L49 (via LTS Wiki)
theorem round_exists (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a := by
  have h1 := Int.emod_nonneg (2 * b + a) (show 2 * a ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (2 * b + a) (show 0 < 2 * a by omega)
  have h3 := Int.emod_add_mul_ediv (2 * b + a) (2 * a)
  refine ⟨(2 * b + a) / (2 * a), ?_, ?_⟩ <;> nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L51-L87 (via LTS Wiki)
theorem bred : ∀ n : ℕ, ∀ A B C : ℤ, A ≤ n → 0 < A → 0 < A * C - B ^ 2 → BRed A B C := by
  intro n
  induction n with
  | zero =>
    intro A B C h1 h2 _
    exfalso
    omega
  | succ n ih =>
    intro A B C hn hA hD
    obtain ⟨k, hk1, hk2⟩ := round_exists A B hA
    obtain ⟨B1, hB1⟩ : ∃ B1, B1 = B - k * A := ⟨_, rfl⟩
    obtain ⟨C1, hC1⟩ : ∃ C1, C1 = A * k ^ 2 - 2 * B * k + C := ⟨_, rfl⟩
    rw [← hB1] at hk1 hk2
    have hD1 : A * C1 - B1 ^ 2 = A * C - B ^ 2 := by subst hB1 hC1; ring
    have key : BRed A B1 C1 := by
      by_cases hc : A ≤ C1
      · have e1 : bA A B1 C1 1 0 = A := by simp only [bA]; ring
        have e2 : bB A B1 C1 1 0 0 1 = B1 := by simp only [bB]; ring
        have e3 : bA A B1 C1 0 1 = C1 := by simp only [bA]; ring
        refine ⟨1, 0, 0, 1, by ring, ?_, ?_, ?_, ?_⟩
        · rw [e1]; exact hA
        · rw [e1, e2]; exact hk1
        · rw [e1, e2]; exact hk2
        · rw [e1, e3]; exact hc
      · have hC1pos : 0 < C1 := by
          by_contra h
          rw [not_lt] at h
          nlinarith [mul_nonneg hA.le (neg_nonneg.mpr h), sq_nonneg B1]
        have hD2 : 0 < C1 * A - (-B1) ^ 2 := by
          have : C1 * A - (-B1) ^ 2 = A * C1 - B1 ^ 2 := by ring
          linarith
        have h := ih C1 (-B1) A (by omega) hC1pos hD2
        refine BRed.comp 0 (-1) 1 0 (by ring) ?_ ?_ ?_ h <;> simp only [bA, bB] <;> ring
    refine BRed.comp 1 (-k) 0 1 (by ring) ?_ ?_ ?_ key
    · simp only [bA]; ring
    · simp only [bB]; rw [hB1]; ring
    · simp only [bA]; rw [hC1]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L89-L98 (via LTS Wiki)
theorem bred_bound (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 0 < bA A B C p r ∧
      -bA A B C p r ≤ 2 * bB A B C p q r s ∧
      2 * bB A B C p q r s ≤ bA A B C p r ∧ bA A B C p r ≤ bA A B C q s ∧
      bA A B C p r * bA A B C q s - bB A B C p q r s ^ 2 = A * C - B ^ 2 := by
  obtain ⟨p, q, r, s, hd, h⟩ := bred A.toNat A B C (Int.self_le_toNat A) hA hD
  refine ⟨p, q, r, s, hd, h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  have e : bA A B C p r * bA A B C q s - bB A B C p q r s ^ 2 =
      (A * C - B ^ 2) * (p * s - q * r) ^ 2 := by simp only [bA, bB]; ring
  rw [e, hd]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L100-L104 (via LTS Wiki)
theorem aux_bound (A B C D : ℤ) (hpos : 0 < A) (hl : -A ≤ 2 * B) (hu : 2 * B ≤ A)
    (hle : A ≤ C) (hdet : A * C - B ^ 2 = D) : 3 * A ^ 2 ≤ 4 * D := by
  have e1 : 0 ≤ (A - 2 * B) * (A + 2 * B) := mul_nonneg (by linarith) (by linarith)
  have e2 : A * A ≤ A * C := mul_le_mul_of_nonneg_left hle hpos.le
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L106-L118 (via LTS Wiki)
theorem aux_lt (a c22 c12 A : ℤ) (hge : 2 ≤ a) (hminor : c22 * a - c12 ^ 2 = A)
    (hpos : 0 < A) (hbound : 3 * A ^ 2 ≤ 4 * a) (hk1 : -a ≤ 2 * c12) (hk2 : 2 * c12 ≤ a) :
    c22 < a := by
  by_contra h
  rw [not_lt] at h
  have e0 : 0 ≤ (a - 2 * c12) * (a + 2 * c12) := mul_nonneg (by linarith) (by linarith)
  have e2 : a * a ≤ c22 * a := mul_le_mul_of_nonneg_right h (by linarith)
  have e3 : 3 * a ^ 2 ≤ 4 * A := by nlinarith
  have e3' : 2 * a ≤ a * a := mul_le_mul_of_nonneg_right hge (by linarith)
  have e4 : 3 * a ≤ 2 * A := by nlinarith
  have e5 : 9 * A ^ 2 ≤ 8 * A := by linarith
  have e6 : 0 ≤ A * (A - 1) := mul_nonneg hpos.le (by linarith)
  nlinarith

/-! Ternary forms. -/

/-- The ternary quadratic form with the given coefficients. -/
def tform (a11 a12 a13 a22 a23 a33 x y z : ℤ) : ℤ :=
  a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z

/-- The function is a sum of three squares of integer linear forms. -/
def IsSum3 (f : ℤ → ℤ → ℤ → ℤ) : Prop :=
  ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33 : ℤ, ∀ x y z : ℤ,
    f x y z = (u11 * x + u12 * y + u13 * z) ^ 2 + (u21 * x + u22 * y + u23 * z) ^ 2 +
      (u31 * x + u32 * y + u33 * z) ^ 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L132-L144 (via LTS Wiki)
theorem IsSum3.of_subst {f g : ℤ → ℤ → ℤ → ℤ} (m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℤ)
    (hfg : ∀ x y z : ℤ, f x y z = g (m11 * x + m12 * y + m13 * z)
      (m21 * x + m22 * y + m23 * z) (m31 * x + m32 * y + m33 * z))
    (h : IsSum3 g) : IsSum3 f := by
  obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hu⟩ := h
  refine ⟨u11 * m11 + u12 * m21 + u13 * m31, u11 * m12 + u12 * m22 + u13 * m32,
    u11 * m13 + u12 * m23 + u13 * m33, u21 * m11 + u22 * m21 + u23 * m31,
    u21 * m12 + u22 * m22 + u23 * m32, u21 * m13 + u22 * m23 + u23 * m33,
    u31 * m11 + u32 * m21 + u33 * m31, u31 * m12 + u32 * m22 + u33 * m32,
    u31 * m13 + u32 * m23 + u33 * m33, ?_⟩
  intro x y z
  rw [hfg, hu]
  ring

/-- The case of leading coefficient one. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L147-L177 (via LTS Wiki)
theorem tern_one (a12 a13 a22 a23 a33 : ℤ) (h2 : 0 < a22 - a12 ^ 2)
    (h3 : a22 * a33 + 2 * a12 * a13 * a23 - a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
    IsSum3 (tform 1 a12 a13 a22 a23 a33) := by
  have hD : (a22 - a12 ^ 2) * (a33 - a13 ^ 2) - (a23 - a12 * a13) ^ 2 = 1 := by
    linear_combination h3
  obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
    bred_bound (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) h2 (by rw [hD]; norm_num)
  rw [hD] at hdet
  obtain ⟨A', hA'⟩ : ∃ A', A' = bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p r :=
    ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ :
      ∃ B', B' = bB (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p q r s := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) q s :=
    ⟨_, rfl⟩
  rw [← hA'] at hpos hl hu hdet hle
  rw [← hB'] at hl hu hdet
  rw [← hC'] at hle hdet
  have hA1 : A' = 1 := by nlinarith
  subst hA1
  have hB0 : B' = 0 := by omega
  subst hB0
  have hC1 : C' = 1 := by linarith
  subst hC1
  simp only [bA, bB] at hA' hB' hC'
  refine ⟨1, a12, a13, 0, s, -q, 0, -r, p, ?_⟩
  intro x y z
  simp only [tform]
  linear_combination
    (-((a22 - a12 ^ 2) * y ^ 2 + 2 * (a23 - a12 * a13) * y * z + (a33 - a13 ^ 2) * z ^ 2) *
      (p * s - q * r + 1)) * hd - (s * y - q * z) ^ 2 * hA' -
      2 * (s * y - q * z) * (-r * y + p * z) * hB' - (-r * y + p * z) ^ 2 * hC'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L179-L250 (via LTS Wiki)
theorem tern : ∀ n : ℕ, ∀ a11 a12 a13 a22 a23 a33 : ℤ, a11 ≤ n → 0 < a11 →
    0 < a11 * a22 - a12 ^ 2 →
    a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1 →
    IsSum3 (tform a11 a12 a13 a22 a23 a33) := by
  intro n
  induction n with
  | zero =>
    intro a11 a12 a13 a22 a23 a33 h0 h1 _ _
    exfalso
    omega
  | succ n ih =>
    intro a11 a12 a13 a22 a23 a33 hn h1 h2 h3
    by_cases hone : a11 = 1
    · subst hone
      exact tern_one a12 a13 a22 a23 a33 (by linarith) (by linarith)
    have hge : 2 ≤ a11 := by omega
    have hD : (a11 * a22 - a12 ^ 2) * (a11 * a33 - a13 ^ 2) - (a11 * a23 - a12 * a13) ^ 2 =
        a11 := by linear_combination a11 * h3
    obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
      bred_bound (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) h2
        (by rw [hD]; exact h1)
    rw [hD] at hdet
    obtain ⟨b12, hb12⟩ : ∃ b12, b12 = a12 * p + a13 * r := ⟨_, rfl⟩
    obtain ⟨b13, hb13⟩ : ∃ b13, b13 = a12 * q + a13 * s := ⟨_, rfl⟩
    obtain ⟨b22, hb22⟩ : ∃ b22, b22 = a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2 := ⟨_, rfl⟩
    obtain ⟨b23, hb23⟩ : ∃ b23, b23 = a22 * p * q + a23 * (p * s + q * r) + a33 * r * s :=
      ⟨_, rfl⟩
    obtain ⟨b33, hb33⟩ : ∃ b33, b33 = a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2 := ⟨_, rfl⟩
    obtain ⟨k, hk1, hk2⟩ := round_exists a11 b12 h1
    obtain ⟨c12, hc12⟩ : ∃ c12, c12 = b12 - k * a11 := ⟨_, rfl⟩
    obtain ⟨c22, hc22⟩ : ∃ c22, c22 = b22 - 2 * k * b12 + k ^ 2 * a11 := ⟨_, rfl⟩
    obtain ⟨c23, hc23⟩ : ∃ c23, c23 = b23 - k * b13 := ⟨_, rfl⟩
    rw [← hc12] at hk1 hk2
    obtain ⟨A', hA'⟩ :
        ∃ A', A' = bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p r :=
      ⟨_, rfl⟩
    obtain ⟨B', hB'⟩ : ∃ B', B' =
        bB (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p q r s :=
      ⟨_, rfl⟩
    obtain ⟨C', hC'⟩ :
        ∃ C', C' = bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) q s :=
      ⟨_, rfl⟩
    rw [← hA'] at hpos hl hu hdet hle
    rw [← hB'] at hl hu hdet
    rw [← hC'] at hle hdet
    have hbound : 3 * A' ^ 2 ≤ 4 * a11 := aux_bound A' B' C' a11 hpos hl hu hle hdet
    have hminor : c22 * a11 - c12 ^ 2 = A' := by
      rw [hA']; subst hc12 hc22 hb12 hb22; simp only [bA]; ring
    have hc22pos : 0 < c22 := by
      by_contra h
      rw [not_lt] at h
      have e1 := mul_nonneg h1.le (neg_nonneg.mpr h)
      have e2 := sq_nonneg c12
      clear ih hdet hD hb12 hb13 hb22 hb23 hb33 hc12 hc22 hc23 hA' hB' hC'
      nlinarith
    have hlt : c22 < a11 := aux_lt a11 c22 c12 A' hge hminor hpos hbound hk1 hk2
    have hdet3 : c22 * a11 * b33 + 2 * c12 * c23 * b13 - c22 * b13 ^ 2 - a11 * c23 ^ 2 -
        b33 * c12 ^ 2 = 1 := by
      have e : c22 * a11 * b33 + 2 * c12 * c23 * b13 - c22 * b13 ^ 2 - a11 * c23 ^ 2 -
          b33 * c12 ^ 2 =
          (a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 -
            a33 * a12 ^ 2) * (p * s - q * r) ^ 2 := by
        subst hc12 hc22 hc23 hb12 hb13 hb22 hb23 hb33; ring
      rw [e, h3, hd]; norm_num
    have hIH := ih c22 c12 c23 a11 b13 b33 (by omega) hc22pos (by rw [hminor]; exact hpos) hdet3
    refine IsSum3.of_subst 0 s (-q) 1 (k * s) (-(k * q)) 0 (-r) p ?_ hIH
    intro x y z
    subst hc12 hc22 hc23 hb12 hb13 hb22 hb23 hb33
    simp only [tform]
    linear_combination
      (-(a22 * y ^ 2 + a33 * z ^ 2 + 2 * a23 * y * z) * (p * s - q * r + 1) -
        2 * a12 * x * y - 2 * a13 * x * z) * hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L252-L257 (via LTS Wiki)
theorem forms_main (a11 a12 a13 a22 a23 a33 : ℤ) (h1 : 0 < a11) (h2 : 0 < a11 * a22 - a12 ^ 2)
    (h3 : a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
    ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33 : ℤ, ∀ x y z : ℤ,
      a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z =
        (u11 * x + u12 * y + u13 * z) ^ 2 + (u21 * x + u22 * y + u23 * z) ^ 2 + (u31 * x + u32 * y + u33 * z) ^ 2 :=
  tern a11.toNat a11 a12 a13 a22 a23 a33 (Int.self_le_toNat a11) h1 h2 h3

end ThreeSquares

namespace ThreeSquares

open scoped NumberTheorySymbols

/-- If the Jacobi symbol of `-d` at a prime `p` is one, then `-d` is a square mod `p`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L266-L279 (via LTS Wiki)
lemma exists_sq_of_jacobi (p d : ℕ) (hp : p.Prime) (h : J(-(d : ℤ) | p) = 1) :
    ∃ b : ℤ, (p : ℤ) ∣ b ^ 2 + d := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have h0 : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [(legendreSym.eq_zero_iff p _).mpr h0] at h
    exact absurd h (by norm_num)
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p h0).mp h
  refine ⟨(x.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination -hx

/-- Splitting off the sign. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L282-L283 (via LTS Wiki)
lemma jacobi_neg (p d : ℕ) : J(-(d : ℤ) | p) = J(-1 | p) * J((d : ℤ) | p) := by
  rw [← jacobiSym.mul_left, neg_one_mul]

/-- First reciprocity computation: `p` and `d` both `1` mod `4`, `p = -1` mod `d`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L286-L302 (via LTS Wiki)
lemma jacobi_case_one (p d : ℕ) (hp4 : p % 4 = 1) (hd4 : d % 4 = 1) (hdvd : d ∣ p + 1) :
    J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have h1 : J(-1 | p) = 1 := by
    rw [jacobiSym.at_neg_one hpodd, ZMod.χ₄_nat_one_mod_four hp4]
  have h2 : J((d : ℤ) | p) = J((p : ℤ) | d) :=
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpodd
  have h3 : J((p : ℤ) | d) = J(-1 | d) := by
    apply jacobiSym.mod_left'
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
    have e : (p : ℤ) - -1 = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    exact Int.natCast_dvd_natCast.mpr hdvd
  have h4 : J(-1 | d) = 1 := by
    rw [jacobiSym.at_neg_one hdodd, ZMod.χ₄_nat_one_mod_four hd4]
  rw [jacobi_neg, h1, h2, h3, h4]; rfl

/-- If `2 p = -1` mod `d` and `d` is `1` or `3` mod `8`, then `p` has Jacobi symbol one at `d`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L305-L322 (via LTS Wiki)
lemma jacobi_p_d (p d : ℕ) (hd8 : d % 8 = 1 ∨ d % 8 = 3) (hdvd : d ∣ 2 * p + 1) :
    J((p : ℤ) | d) = 1 := by
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have h3 : J(2 * (p : ℤ) | d) = J(-1 | d) := by
    apply jacobiSym.mod_left'
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
    have e : 2 * (p : ℤ) - -1 = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    exact Int.natCast_dvd_natCast.mpr hdvd
  rw [jacobiSym.mul_left, jacobiSym.at_two hdodd, jacobiSym.at_neg_one hdodd,
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h3
  rcases hd8 with h | h
  · have h2 : d % 2 = 1 := by omega
    have h4 : d % 4 = 1 := by omega
    simpa [h, h2, h4] using h3
  · have h2 : d % 2 = 1 := by omega
    have h4 : d % 4 = 3 := by omega
    simpa [h, h2, h4] using h3

/-- Second reciprocity computation. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L325-L337 (via LTS Wiki)
lemma jacobi_case_two (p d : ℕ)
    (hres : (p % 4 = 1 ∧ (d % 8 = 1 ∨ d % 8 = 3)) ∨ (p % 4 = 3 ∧ d % 8 = 3))
    (hdvd : d ∣ 2 * p + 1) : J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hpd : J((p : ℤ) | d) = 1 := jacobi_p_d p d (by omega) hdvd
  rw [jacobi_neg, jacobiSym.at_neg_one hpodd]
  rcases hres with ⟨hp4, -⟩ | ⟨hp4, hd8⟩
  · rw [ZMod.χ₄_nat_one_mod_four hp4,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd, hpd]; rfl
  · have hd4 : d % 4 = 3 := by omega
    rw [ZMod.χ₄_nat_three_mod_four hp4,
      jacobiSym.quadratic_reciprocity_three_mod_four hd4 hp4, hpd]; rfl

/-- Dirichlet in the shape we need. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L340-L350 (via LTS Wiki)
lemma exists_prime_in_progression (N r : ℕ) (hN : 0 < N) (hr : r.Coprime (4 * N))
    (hlt : r < 4 * N) : ∃ p j : ℕ, p.Prime ∧ p = 4 * N * j + r := by
  obtain ⟨p, -, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * N) (a := r) (by omega) hr
  refine ⟨p, p / (4 * N), hp, ?_⟩
  have h1 := Nat.div_add_mod p (4 * N)
  have h2 : p % (4 * N) = r := by
    have : p % (4 * N) = r % (4 * N) := hmod
    rw [this, Nat.mod_eq_of_lt hlt]
  rw [h2] at h1
  exact h1.symm

/-- Coprimality from a linear relation. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L353-L362 (via LTS Wiki)
lemma coprime_four_mul (N r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) :
    r.Coprime (4 * N) := by
  apply Nat.Coprime.mul_right
  · have : Nat.Coprime r (2 ^ 2) :=
      Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd))
    simpa using this
  · have hg1 : Nat.gcd r N ∣ a * r := Dvd.dvd.mul_left (Nat.gcd_dvd_left r N) a
    have hg2 : Nat.gcd r N ∣ a * r + 1 := by
      rw [h]; exact Dvd.dvd.mul_left (Nat.gcd_dvd_right r N) b
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg1).mp hg2)

/-- Lifting a root mod an odd `p` to a root mod `2 p`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L365-L381 (via LTS Wiki)
lemma lift_two (p d : ℕ) (hp2 : p % 2 = 1) (hd : d % 2 = 1) (b0 : ℤ)
    (h : (p : ℤ) ∣ b0 ^ 2 + d) : ∃ b : ℤ, (2 * p : ℤ) ∣ b ^ 2 + d := by
  obtain ⟨b, hb2, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (p : ℤ) ∣ b ^ 2 + d := by
    rcases Int.emod_two_eq_zero_or_one b0 with h0 | h1
    · refine ⟨b0 + p, by omega, ?_⟩
      have : (b0 + p) ^ 2 + (d : ℤ) = (b0 ^ 2 + d) + p * (2 * b0 + p) := by ring
      rw [this]
      exact dvd_add h (dvd_mul_right _ _)
    · exact ⟨b0, h1, h⟩
  refine ⟨b, ?_⟩
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    have : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp2)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  apply hcop.mul_dvd _ hb
  obtain ⟨k, hk⟩ : ∃ k : ℤ, b = 2 * k + 1 := ⟨b / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (d : ℤ) = 2 * m + 1 := ⟨(d : ℤ) / 2, by omega⟩
  exact ⟨2 * k ^ 2 + 2 * k + m + 1, by rw [hk, hm]; ring⟩

/-- The odd case, uniformly in the auxiliary data. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L384-L409 (via LTS Wiki)
lemma arith_odd (N r c : ℕ) (hN : 2 ≤ N) (hrel : 2 * r + 1 = c * N) (hc : c % 2 = 1)
    (hres : (r % 4 = 1 ∧ (c % 8 = 1 ∨ c % 8 = 3)) ∨ (r % 4 = 3 ∧ c % 8 = 3))
    (hlt : r < 4 * N) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  have hcop : r.Coprime (4 * N) := coprime_four_mul N r 2 c (by omega) hrel
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_progression N r (by omega) hcop hlt
  have hp4 : p % 4 = r % 4 := by
    rw [hpeq, mul_assoc, Nat.mul_add_mod]
  have hdN : (8 * j + c) * N = 2 * p + 1 := by
    rw [hpeq]; linear_combination -hrel
  have hd8 : (8 * j + c) % 8 = c % 8 := by rw [Nat.mul_add_mod]
  have hjac : J(-((8 * j + c : ℕ) : ℤ) | p) = 1 :=
    jacobi_case_two p (8 * j + c) (by omega) ⟨N, hdN.symm⟩
  obtain ⟨b0, hb0⟩ := exists_sq_of_jacobi p (8 * j + c) hp hjac
  obtain ⟨b, hb⟩ := lift_two p (8 * j + c) (by omega) (by omega) b0 hb0
  have hdN' : (((8 * j + c : ℕ) : ℤ)) * N - 1 = 2 * p := by
    have : (((8 * j + c) * N : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hdN]
    push_cast at this ⊢
    linarith
  refine ⟨((8 * j + c : ℕ) : ℤ), b, ?_, ?_, ?_⟩
  · have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  · rw [hdN']
    have := hp.pos
    positivity
  · rw [hdN']; exact hb

/-- The case `N = 2` mod `4`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L412-L433 (via LTS Wiki)
lemma arith_even (N : ℕ) (hN : N % 4 = 2) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  have hcop : r.Coprime (4 * (r + 1)) := coprime_four_mul (r + 1) r 1 1 (by omega) (by ring)
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_progression (r + 1) r (by omega) hcop (by omega)
  have hp4 : p % 4 = 1 := by
    rw [hpeq, mul_assoc, Nat.mul_add_mod]; omega
  have hdN : (4 * j + 1) * (r + 1) = p + 1 := by
    rw [hpeq]; ring
  have hjac : J(-((4 * j + 1 : ℕ) : ℤ) | p) = 1 :=
    jacobi_case_one p (4 * j + 1) hp4 (by omega) ⟨r + 1, hdN.symm⟩
  obtain ⟨b, hb⟩ := exists_sq_of_jacobi p (4 * j + 1) hp hjac
  have hdN' : (((4 * j + 1 : ℕ) : ℤ)) * ((r + 1 : ℕ) : ℤ) - 1 = p := by
    have : (((4 * j + 1) * (r + 1) : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hdN]
    push_cast at this ⊢
    linarith
  refine ⟨((4 * j + 1 : ℕ) : ℤ), b, ?_, ?_, ?_⟩
  · have : 0 < 4 * j + 1 := by omega
    exact_mod_cast this
  · rw [hdN']
    exact_mod_cast hp.pos
  · rw [hdN']; exact hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L435-L444 (via LTS Wiki)
theorem arith_main (n : ℤ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * n - 1 ∧ (d * n - 1) ∣ b ^ 2 + d := by
  lift n to ℕ using by omega
  have hN : 2 ≤ n := by exact_mod_cast hn
  have hcases : n % 4 = 2 ∨ n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 := by omega
  rcases hcases with h | h | h | h
  · exact arith_even n h
  · exact arith_odd n ((3 * n - 1) / 2) 3 hN (by omega) (by omega) (by omega) (by omega)
  · exact arith_odd n ((n - 1) / 2) 1 hN (by omega) (by omega) (by omega) (by omega)
  · exact arith_odd n ((3 * n - 1) / 2) 3 hN (by omega) (by omega) (by omega) (by omega)

end ThreeSquares

namespace ThreeSquares

/-- A nonnegative integer that is not divisible by 4 and not 7 mod 8 is a sum of three squares. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a260625.R1.H1.lean#L451-L470 (via LTS Wiki)
theorem sum_three_sq_of_good (n : ℤ) (hn : 0 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases lt_or_ge n 2 with hlt | hge
  · have h1 : n = 1 := by omega
    exact ⟨1, 0, 0, by rw [h1]; norm_num⟩
  · obtain ⟨d, b, hd, hdn, a11, ha11⟩ := arith_main n hge h4 h8
    have hpos : 0 < a11 := by
      have hb : 0 < b ^ 2 + d := by positivity
      rw [ha11] at hb
      by_contra hneg
      have : (d * n - 1) * a11 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdn.le (not_lt.mp hneg)
      linarith
    obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hU⟩ :=
      forms_main a11 b 1 (d * n - 1) 0 n hpos
        (by
          have e : a11 * (d * n - 1) - b ^ 2 = d := by linear_combination (-1 : ℤ) * ha11
          rw [e]; exact hd) (by linear_combination (-n) * ha11)
    refine ⟨u13, u23, u33, ?_⟩
    have := hU 0 0 1
    linear_combination -this

end ThreeSquares
namespace FourSquares13
open ThreeSquares

def Root (D n : ℕ) := ∃ t : ℤ, (n : ℤ) ∣ t^2 + D

lemma reduce_root {D n : ℕ} (hd : 0 < D) (hn : 0 < n) (h : Root D n) :
    ∃ A B C x y : ℤ, 0 < A ∧ -A ≤ 2*B ∧ 2*B ≤ A ∧ A ≤ C ∧
      A*C-B^2 = D ∧ 3*A^2 ≤ 4*D ∧ (n:ℤ) = A*x^2+2*B*x*y+C*y^2 := by
  obtain ⟨t,k,hk⟩ := h
  have he : (n:ℤ)*k-t^2 = D := by linarith
  obtain ⟨p,q,r,s,hps,ha,hb,hb',hc,hdet⟩ :=
    bred_bound n t k (by positivity) (by rw [he]; positivity)
  rw [he] at hdet
  refine ⟨_,_,_,s,-r,ha,hb,hb',hc,hdet,aux_bound _ _ _ _ ha hb hb' hc hdet,?_⟩
  unfold bA bB
  linear_combination -(n:ℤ) * (p*s-q*r+1) * hps

lemma small_forms {A B C D : ℤ} (hd : D=6 ∨ D=14 ∨ D=22)
    (ha : 0<A) (hb : -A ≤ 2*B) (hb' : 2*B ≤ A) (hc : A ≤ C)
    (he : A*C-B^2=D) (hl : 3*A^2 ≤ 4*D) :
    (A=1 ∧ B=0 ∧ C=D) ∨ (A=2 ∧ B=0 ∧ 2*C=D) ∨
      (D=14 ∧ A=3 ∧ (B=1 ∨ B= -1) ∧ C=5) := by
  have h5 : A ≤ 5 := by nlinarith [show D ≤ 22 by omega]
  have hB : -2 ≤ B := by omega
  have hB' : B ≤ 2 := by omega
  interval_cases A <;> interval_cases B <;> norm_num at he <;> omega

lemma square_eight (x : ℤ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  rw [sq,Int.mul_emod]
  have h := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
  have h' := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
  interval_cases x%8 <;> decide

lemma diagonal_norm {D n : ℕ} (hd : D=6 ∨ D=22) (hn : n%8=7) (h : Root D n) :
    ∃ x y : ℤ, (n:ℤ) = x^2 + D*y^2 := by
  obtain ⟨A,B,C,x,y,ha,hb,hb',hc,he,hl,hn'⟩ :=
    reduce_root (by omega) (by omega) h
  rcases small_forms (by omega) ha hb hb' hc he hl with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,hc'⟩ | ht
  · exact ⟨x,y,by simpa using hn'⟩
  · have := square_eight x
    have := square_eight y
    rcases hd with rfl|rfl
    · rw [show C=3 by omega] at hn'
      omega
    · rw [show C=11 by omega] at hn'
      omega
  · omega

lemma form14 {n : ℕ} (hn : n%8=3 ∨ n%8=5) (h : Root 14 n) :
    ∃ x y : ℤ, (n:ℤ) = 3*x^2+2*x*y+5*y^2 := by
  obtain ⟨A,B,C,x,y,ha,hb,hb',hc,he,hl,hn'⟩ :=
    reduce_root (by decide) (by omega) h
  have := square_eight x
  have := square_eight y
  rcases small_forms (by omega) ha hb hb' hc he hl with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,hc'⟩ | ⟨-,rfl,hb1,rfl⟩
  · norm_num at hn'
    omega
  · rw [show C=7 by omega] at hn'
    norm_num at hn'
    omega
  · rcases hb1 with rfl|rfl
    · exact ⟨x,y, by simpa using hn'⟩
    · exact ⟨x,-y, by rw [hn']; ring⟩

lemma mixed_norm {a b : ℕ} (ha : a%8=3) (hb : b%8=5) (h : Root 14 (a*b)) :
    ∃ x y : ℤ, ((a*b:ℕ) : ℤ) = x^2 + 14*y^2 := by
  obtain ⟨t,ht⟩ := h
  rw [Nat.cast_mul] at ht
  obtain ⟨x,y,h₁⟩ := form14 (.inl ha) ⟨t, dvd_trans (dvd_mul_right _ _) ht⟩
  obtain ⟨u,v,h₂⟩ := form14 (.inr hb) ⟨t, dvd_trans (dvd_mul_left _ _) ht⟩
  refine ⟨3*x*u+x*v+y*u+5*y*v,x*v-y*u,?_⟩
  rw [Nat.cast_mul,h₁,h₂]
  ring

end FourSquares13

namespace FourSquares13

section Field
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

lemma square_factor_of_product_neg_one (hn : ¬IsSquare (-1 : K))
    {x y : K} (h : x * y = -1) : IsSquare x ∨ IsSquare y := by
  by_contra! hb
  have a := quadraticChar_neg_one_iff_not_isSquare.mpr hb.1
  have b := quadraticChar_neg_one_iff_not_isSquare.mpr hb.2
  have c := quadraticChar_neg_one_iff_not_isSquare.mpr hn
  rw [← h, map_mul, a, b] at c
  norm_num at c

lemma square_or_neg_square (hn : ¬IsSquare (-1 : K)) (x : K) :
    IsSquare x ∨ IsSquare (-x) := by
  by_cases hx : x = 0
  · simp [hx]
  exact (square_factor_of_product_neg_one hn (x := x) (y := (-x)⁻¹)
    (by rw [inv_neg, mul_neg, mul_inv_cancel₀ hx])).imp_right (fun h => by simpa only [inv_inv] using h.inv)

lemma square_parameter (hn : ¬IsSquare (-1 : K)) (h2 : (2 : K) ≠ 0)
    (c : K) (hc : c ≠ 0) : ∃ a : K, (IsSquare (2:K) → a ≠ 0) ∧ ¬IsSquare (1 + (c * (a ^ 2 - 1)) ^ 2) := by
  classical
  by_contra! h
  let S := Finset.univ.image (fun x : K => x ^ 2)
  have hz : 0 ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  let f := fun t : K => 1 + (t - t⁻¹) / (2 * c)
  have cover : ∀ a ∈ S, (IsSquare (2:K) → a ≠ 0) → a ∈ (S.erase 0).image f := by
    intro a ha ha0
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    let b := c * (x ^ 2 - 1)
    obtain ⟨r, hr⟩ := h x (fun h2' hx => ha0 h2' (by rw [hx]; simp))
    change 1 + b ^ 2 = r * r at hr
    have hm : (b + r) * (b - r) = -1 := by linear_combination hr
    have ht : ∃ t u : K, IsSquare t ∧ t * u = -1 ∧ t + u = 2 * b := by
      rcases square_factor_of_product_neg_one hn hm with hp | hp
      · exact ⟨_, _, hp, hm, by ring⟩
      · exact ⟨_, _, hp, (mul_comm _ _).trans hm, by ring⟩
    obtain ⟨t, u, ⟨y, hy⟩, hmul, hadd⟩ := ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul (hmul ▸ neg_ne_zero.mpr one_ne_zero : t * u ≠ 0)
    have hi : t⁻¹ = -u := by
      apply inv_eq_of_mul_eq_one_right
      rw [mul_neg, hmul, neg_neg]
    refine Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht0, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, by rw [hy, sq]⟩
    · unfold f
      rw [hi, sub_neg_eq_add, hadd]
      dsimp [b]
      field_simp
      ring
  have sub : S ⊆ (S.erase 0).image f := by
    intro a ha
    by_cases ha0 : IsSquare (2:K) → a ≠ 0
    · exact cover a ha ha0
    push Not at ha0
    obtain ⟨⟨x,hx⟩,rfl⟩ := ha0
    have hmem : (2:K) ∈ S := Finset.mem_image.mpr
      ⟨x, Finset.mem_univ _, by rw [sq]; exact hx.symm⟩
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (cover 2 hmem (fun _ => h2))
    obtain ⟨ht0,hts⟩ := Finset.mem_erase.mp ht
    obtain ⟨y,-,hy⟩ := Finset.mem_image.mp hts
    refine Finset.mem_image.mpr ⟨t⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero ht0, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨y⁻¹, Finset.mem_univ _, by rw [inv_pow, hy]⟩
    · unfold f at he ⊢
      rw [inv_inv]
      linear_combination -he
  exact (Finset.card_erase_lt_of_mem hz).not_ge
    ((Finset.card_le_card sub).trans Finset.card_image_le)
end Field

def dir {R : Type*} [CommSemiring R] (u s : R) := (2 * u ^ 2) ^ 2 + 2 * (s * (u + 2 * s)) ^ 2

lemma prime_direction {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ u s r : ZMod p, r ≠ 0 ∧ u+4*s ≠ 0 ∧ r ^ 2 + dir u s = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hlt : 2 < p := lt_of_le_of_ne hp.out.two_le hp2.symm
    exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hlt)
  by_cases h4 : p % 4 ≠ 3
  · obtain ⟨a, ha⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr h4
    have ha0 : a ≠ 0 := by intro e; simp [e] at ha
    refine ⟨1, 0, 2*a, mul_ne_zero h2 ha0, by simp, ?_⟩
    unfold dir
    linear_combination -4 * ha
  push Not at h4
  by_cases h3 : p % 8 = 3
  · obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr (.inr h3)
    have ha0 : a ≠ 0 := by intro e; simp [e, h2] at ha
    refine ⟨0, 1, 2*a, mul_ne_zero h2 ha0, ?_, ?_⟩
    · rw [zero_add, mul_one, show (4:ZMod p) = 2^2 by norm_num]; exact pow_ne_zero _ h2
    unfold dir
    linear_combination -4 * ha
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (.inr (by omega))
  have ha0 : a ≠ 0 := by intro e; simp [e, h2] at ha
  have hn : ¬IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have h16 : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 2 ^ 4 by norm_num]; exact pow_ne_zero _ h2
  have h4' : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h2
  obtain ⟨x, hx0, hx⟩ := square_parameter hn h2 (a/16) (div_ne_zero ha0 h16)
  obtain ⟨y, hy⟩ := (square_or_neg_square hn _).resolve_left hx
  have hy0 : y ≠ 0 := by
    intro e
    rw [e, zero_mul, neg_eq_zero] at hy
    exact hx ⟨0, by rw [hy, zero_mul]⟩
  refine ⟨1, (x-1)/4, 2*y, mul_ne_zero h2 hy0, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ h4', add_sub_cancel]
    exact hx0 ⟨a,ha⟩
  unfold dir
  field_simp at hy ⊢
  linear_combination -4 * hy + 4 * (x^2-1)^2 * ha

lemma nat_prime_direction {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ u s r : ℕ, ¬ p ∣ r ∧ p ∣ r ^ 2 + dir u s * (u+4*s)^2 := by
  obtain ⟨u,s,r,h0,hu,h⟩ := prime_direction hp2
  refine ⟨u.val, s.val, (r*(u+4*s)).val, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact mul_ne_zero h0 hu
  · rw [← ZMod.natCast_eq_zero_iff]
    simp only [dir, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ZMod.natCast_zmod_val]
    unfold dir at h
    linear_combination (u+4*s)^2 * h

lemma lift_root {p D r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hr : ¬p ∣ r) (h : p ∣ r ^ 2 + D) (e : ℕ) :
    ∃ t : ℕ, ¬ p ∣ t ∧ p ^ (e + 1) ∣ t ^ 2 + D := by
  induction e with
  | zero => exact ⟨r, hr, by simpa using h⟩
  | succ e ih =>
    obtain ⟨t, ht, q, hq⟩ := ih
    have h2 : (2 : ZMod p) ≠ 0 := by
      exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_ne hp.out.two_le hp2.symm))
    have ht' : (t : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    let k := (-(q : ZMod p) / (2 * t)).val
    have hk : p ∣ q + 2 * t * k := by
      rw [← ZMod.natCast_eq_zero_iff]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, k, ZMod.natCast_zmod_val,
        mul_div_cancel₀ _ (mul_ne_zero h2 ht'), add_neg_cancel]
    have hd : p ∣ p ^ (e + 1) := dvd_pow_self _ (by omega)
    refine ⟨t + p^(e+1)*k, fun hh => ht ((Nat.dvd_add_iff_left (hd.mul_right k)).mpr hh), ?_⟩
    rw [show (t + p^(e+1)*k)^2 + D =
        p^(e+1)*(q + 2*t*k + p^(e+1)*k^2) by linear_combination hq, pow_succ p (e+1)]
    exact Nat.mul_dvd_mul_left _ (dvd_add hk (hd.mul_right _))

lemma difference_squares {m : ℕ} {r D : ℕ} (h2 : Nat.Coprime 2 m)
    (hr : Nat.Coprime r m) (hd : m ∣ r ^ 2 + D) (n : ℕ) :
    ∃ v w : ℕ, w^2 + D*v^2 ≡ n [MOD m] := by
  have : NeZero m := ⟨by intro h; simp [h] at h2⟩
  have hu : IsUnit (2 : ZMod m) := by exact_mod_cast (ZMod.isUnit_iff_coprime 2 m).mpr h2
  have ht : IsUnit (r : ZMod m) := (ZMod.isUnit_iff_coprime r m).mpr hr
  obtain ⟨w,hw⟩ : (2 : ZMod m) ∣ (n : ZMod m) + 1 := hu.dvd
  obtain ⟨v,hv⟩ : (2 : ZMod m) * r ∣ (n : ZMod m) - 1 := (hu.mul ht).dvd
  have he : (r : ZMod m)^2 + D = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  refine ⟨v.val, w.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
  apply (hu.pow 2).mul_right_cancel
  linear_combination 4 * v^2 * he - (n + 1 + 2*w) * hw + (n - 1 + 2*r*v) * hv

lemma odd_local {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (n e : ℕ) :
    ∃ u s v w : ℕ, w^2 + dir u s*(u+4*s)^2*v^2 ≡ n [MOD p^e] := by
  obtain ⟨u,s,r,hr,h⟩ := nat_prime_direction hp2
  obtain ⟨t,ht,hd⟩ := lift_root hp2 hr h e
  have h2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two hp2)
  have ht' := (hp.out.coprime_iff_not_dvd.mpr ht).symm
  exact ⟨u, s, difference_squares (h2.pow_right e) (ht'.pow_right e)
    (dvd_trans (pow_dvd_pow p (Nat.le_succ e)) hd) n⟩

lemma lift_two {n : ℕ} (hn : n % 8 = 7) (e : ℕ) :
    ∃ b q : ℕ, (2*b+1)^2 + 550 = n + 2^(e+3)*q := by
  induction e with
  | zero =>
    obtain ⟨a,ha⟩ : ∃ a : ℕ, n = 8*a+7 := ⟨n/8, by omega⟩
    refine ⟨4*a, 8*a^2+a+68, ?_⟩
    rw [ha]; ring
  | succ e ih =>
    obtain ⟨b,q,h⟩ := ih
    refine ⟨b + 2^(e+1)*q, (1+b)*q + 2^e*q^2, ?_⟩
    linear_combination h

def value (u s v w : ℕ) := w^2 + dir u s*(u+4*s)^2*v^2

lemma value_congr {m u s v w a b c d : ℕ} (hu : u ≡ a [MOD m]) (hs : s ≡ b [MOD m])
    (hv : v ≡ c [MOD m]) (hw : w ≡ d [MOD m]) :
    value u s v w ≡ value a b c d [MOD m] := by
  have hb := hs.mul (hu.add (hs.mul_left 2))
  exact (hw.pow 2).add ((((hu.pow 2).mul_left 2).pow 2 |>.add
    ((hb.pow 2).mul_left 2)).mul ((hu.add (hs.mul_left 4)).pow 2) |>.mul (hv.pow 2))

theorem local_value {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
    ∃ u s v w : ℕ, value u s v w ≡ n [MOD m] := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p e hp =>
    by_cases hp2 : p = 2
    · subst p
      obtain ⟨b,q,h⟩ := lift_two hn e
      refine ⟨1, 1, 1, 2*b+1, ?_⟩
      have he : value 1 1 1 (2*b+1) = n + 2^(e+3)*q := by
        simpa [value, dir] using h
      rw [he, add_comm]
      exact Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : e ≤ e+3))
        Nat.ModEq.modulus_mul_add
    · have : Fact p.Prime := ⟨hp⟩
      exact odd_local hp2 n e
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨u,s,v,w,h⟩ := iha (by omega)
    obtain ⟨u',s',v',w',h'⟩ := ihb (by omega)
    obtain ⟨U,hu,hu'⟩ := Nat.chineseRemainder hab u u'
    obtain ⟨S,hs,hs'⟩ := Nat.chineseRemainder hab s s'
    obtain ⟨V,hv,hv'⟩ := Nat.chineseRemainder hab v v'
    obtain ⟨W,hw,hw'⟩ := Nat.chineseRemainder hab w w'
    exact ⟨U,S,V,W, (Nat.modEq_and_modEq_iff_modEq_mul hab).mp
      ⟨(value_congr hu hs hv hw).trans h, (value_congr hu' hs' hv' hw').trans h'⟩⟩

lemma dir_square (u s v : ℕ) :
    let x := 2*u^2*v
    let y := s*(u+2*s)*v
    IsSquare ((x+3*y+13*y)*x*y*y) := by
  exact ⟨2*u*(u+4*s)*s*(u+2*s)*v^2, by ring⟩

theorem integral_ratio_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
    ∃ x y w : ℕ, 0 < x ∧ 0 < y ∧ 0 < w ∧
      n ≡ x^2 + y^2 + y^2 + w^2 [MOD m] ∧ ∃ a : ℕ, x*y*y = (x+3*y+13*y)*a^2 := by
  obtain ⟨u,s,v,w,h⟩ := local_value hn m hm
  have add : ∀ a : ℕ, m + a ≡ a [MOD m] :=
    fun a => by simp [Nat.ModEq]
  have hv := (value_congr (add u) (add s) (add v) (add w)).trans h
  let U := m+u
  let S := m+s
  let V := m+v
  let t := (U+4*S)*V
  refine ⟨2*U^2*t,S*(U+2*S)*t,m+w,?_,?_,by omega,?_,U*S*(U+2*S)*V,?_⟩
  · positivity
  · positivity
  · apply hv.symm.trans
    unfold Nat.ModEq
    congr 1
    unfold value dir t U S V
    ring
  · unfold t
    ring

theorem simultaneous_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
    ∃ x y w : ℕ, 0 < x ∧ 0 < y ∧ 0 < w ∧
      n ≡ x^2 + y^2 + y^2 + w^2 [MOD m] ∧ IsSquare ((x+3*y+13*y)*x*y*y) := by
  obtain ⟨x,y,w,hx,hy,hw,he,a,ha⟩ := integral_ratio_congruence hn m hm
  refine ⟨x,y,w,hx,hy,hw,he,(x+3*y+13*y)*a,?_⟩
  linear_combination (x+3*y+13*y)*ha

lemma sq_mod_eight (x : ℕ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  have hm : x^2 % 8 = (x%8)^2 % 8 := Nat.pow_mod x 2 8
  rw [hm]
  have := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases x%8 <;> decide

lemma not_three {n : ℕ} (hn : n % 8 = 7) (a b c : ℕ) :
    n ≠ a^2 + b^2 + c^2 := by
  intro e
  have := sq_mod_eight a
  have := sq_mod_eight b
  have := sq_mod_eight c
  omega

def NeedsLarge (K n : ℕ) : Prop :=
  ∀ w D v : ℕ, n = w^2 + D*v^2 →
    ∃ q : ℕ, q.Prime ∧ K < q ∧ q % 4 = 3 ∧ q ∣ D ∧ ¬Even (padicValNat q D)

theorem forced_factor {K n : ℕ} (hn : n % 8 = 7) (hk : K.factorial ∣ n+1) :
    NeedsLarge K n := by
  intro w D v e
  have hd : ¬∃ a b : ℕ, D = a^2 + b^2 := by
    rintro ⟨a,b,h⟩
    exact not_three hn w (a*v) (b*v) (by rw [e,h]; ring)
  rw [Nat.eq_sq_add_sq_iff] at hd
  push Not at hd
  obtain ⟨q, hq, h4, hodd⟩ := hd
  have hp := Nat.prime_of_mem_primeFactors hq
  have hv := Nat.dvd_of_mem_primeFactors hq
  refine ⟨q,hp,?_,h4,hv,hodd⟩
  by_contra! hle
  have : Fact q.Prime := ⟨hp⟩
  have h₁ : (D : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hv
  have h₂ := (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.dvd_factorial hp.pos hle).trans hk)
  rw [e] at h₂
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (w : ZMod q)) _ h4
  simpa [h₁, eq_neg_iff_add_eq_zero] using h₂

lemma progression {K n : ℕ} (h : 8 * K.factorial ∣ n + 1) :
    n % 8 = 7 ∧ NeedsLarge K n := by
  have h8 : 8 ∣ n + 1 := dvd_trans (dvd_mul_right _ _) h
  have hn : n % 8 = 7 := by omega
  exact ⟨hn, forced_factor hn (dvd_trans (dvd_mul_left _ _) h)⟩

theorem prime_obstruction (K N : ℕ) :
    ∃ p > N, p.Prime ∧ p % 8 = 7 ∧ NeedsLarge K p := by
  let m := 8 * K.factorial
  have : NeZero m := ⟨by unfold m; positivity⟩
  obtain ⟨p,hp,hp',he⟩ := Nat.forall_exists_prime_gt_and_eq_mod (isUnit_one.neg :
    IsUnit (-1 : ZMod m)) N
  refine ⟨p,hp,hp',progression ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  change ((p+1 : ℕ) : ZMod m) = 0
  simp [he]

def Good (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, 0 < x ∧ z ≤ y ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare ((x + 3 * y + 13 * z) * x * y * z)

theorem exact_large_factor_examples (K N : ℕ) :
    ∃ n > N, n % 8 = 7 ∧ NeedsLarge K n ∧ Good n := by
  let m := 8 * K.factorial
  have hm : 0 < m := by unfold m; positivity
  have h8 : 8 ∣ m := dvd_mul_right _ _
  obtain ⟨x,y,w,hx,hy,hw,h,hs⟩ :=
    simultaneous_congruence (n:=m-1) (by omega) m hm.ne'
  let W := m*N+w
  have hW : w ≡ W [MOD m] := Nat.ModEq.modulus_mul_add.symm
  let n := x^2 + y^2 + y^2 + W^2
  have he : m-1 ≡ n [MOD m] := h.trans ((hW.pow 2).add_left _)
  have hd : m ∣ n+1 := ((he.add_right 1).dvd_iff (dvd_refl m)).mp
    (by rw [Nat.sub_add_cancel hm])
  obtain ⟨hn,hk⟩ := progression hd
  have hl : N < W := by unfold W; nlinarith
  exact ⟨n, by unfold n; nlinarith, hn,hk,x,y,y,W,hx,le_rfl,rfl,hs⟩

lemma split_square {L H : ℕ} (hL : 0 < L) (hs : IsSquare (L*H)) :
    ∃ g b a : ℕ, 0 < g ∧ Nat.Coprime b a ∧ L = g*b^2 ∧ H = g*a^2 := by
  obtain ⟨g, l, k, hg, hc, hl, hk⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left H hL)
  obtain ⟨r,hr⟩ := hs
  rw [hl,hk] at hr
  have he : g^2 * (l*k) = r^2 := by rw [sq r, ← hr]; ring
  have hd : g ∣ r := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_,he.symm⟩
  obtain ⟨t,ht⟩ := hd
  rw [ht, mul_pow] at he
  have he' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g^2) he
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc) he'
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm)
    ((mul_comm k l).trans he')
  rw [hb,ha] at hc
  refine ⟨g,b,a, hg, ?_, by rw [hl,hb,mul_comm], by rw [hk,ha,mul_comm]⟩
  exact (hc.of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0))).of_dvd_right
    (dvd_pow_self _ (by decide : 2 ≠ 0))

lemma sharp_linear_bound {x y z w : ℕ} (hzy : z ≤ y) :
    (x + 3*y + 13*z)^2 ≤ 129 * (x^2+y^2+z^2+w^2) := by
  calc
    _ ≤ (x + 8*y + 8*z)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by
      have a : 0 ≤ ((8:ℤ)*x-y)^2 := sq_nonneg _
      have b : 0 ≤ ((8:ℤ)*x-z)^2 := sq_nonneg _
      have c : 0 ≤ ((y:ℤ)-z)^2 := sq_nonneg _
      zify
      linarith only [a,b,c,sq_nonneg (w : ℤ)]

def DivisorCover (n : ℕ) : Prop :=
  ∃ y z g d b a w : ℕ, 0 < z ∧ z ≤ y ∧ 0 < g ∧
    g*d = y*z*(3*y+13*z) ∧ Nat.Coprime b a ∧ a^2+d = y*z*b^2 ∧
    b^4 ≤ 129*n ∧ 3*y+13*z < g*b^2 ∧
    n = (g*b^2-(3*y+13*z))^2 + y^2 + z^2 + w^2

theorem divisor_criterion {n : ℕ} (hn : n%8 = 7) : Good n ↔ DivisorCover n := by
  constructor
  · rintro ⟨x,y,z,w,hx,hzy,he,hs⟩
    have hz : 0 < z := by
      by_contra! hz
      exact not_three hn x y w (by simpa [show z=0 by omega] using he)
    rw [mul_assoc (_*x) y z, mul_assoc] at hs
    obtain ⟨g,b,a,hg,hba,hL,hH⟩ := split_square (by positivity) hs
    have h1 : g*a^2 + y*z*(3*y+13*z) = g*(y*z*b^2) := by
      rw [← hH]
      linear_combination y*z*hL
    have h2 : g ∣ y*z*(3*y+13*z) :=
      (Nat.dvd_add_iff_right (dvd_mul_right g (a^2))).mpr (h1 ▸ dvd_mul_right _ _)
    obtain ⟨d,hd⟩ := h2
    rw [hd, ← mul_add] at h1
    have h3 := Nat.eq_of_mul_eq_mul_left hg h1
    refine ⟨y,z,g,d,b,a,w,hz,hzy,hg,hd.symm,hba,h3,?_,by omega,?_⟩
    · rw [he, show b^4 = (b^2)^2 by ring]
      apply le_trans _ (sharp_linear_bound hzy)
      apply Nat.pow_le_pow_left
      have := Nat.le_mul_of_pos_left (b^2) hg
      omega
    · rw [show g*b^2 - (3*y+13*z) = x by omega]
      exact he
  · rintro ⟨y,z,g,d,b,a,w,_,hzy,_,hd,_,ha,_,hlt,he⟩
    let x := g*b^2-(3*y+13*z)
    have hL : x+3*y+13*z = g*b^2 := by unfold x; omega
    have hH : x*y*z = g*a^2 := by
      linear_combination y*z*hL + hd - g*ha
    refine ⟨x,y,z,w,Nat.sub_pos_of_lt hlt,hzy,he,g*a*b,?_⟩
    rw [hL, show g*b^2*x*y*z = g*b^2*(x*y*z) by ring, hH]
    ring


lemma Good.scale {n : ℕ} (h : Good n) {k : ℕ} (hk : 0 < k) : Good (k^2*n) := by
  obtain ⟨x,y,z,w,hx,hzy,he,r,hr⟩ := h
  refine ⟨k*x,k*y,k*z,k*w,by positivity,Nat.mul_le_mul_left _ hzy,by rw [he]; ring,
    k^2*r,?_⟩
  linear_combination k^4 * hr

lemma good_of_three {n : ℕ} (hn : 0 < n) {a b c : ℕ} (h : n = a^2+b^2+c^2) :
    Good n := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := by intro e; simp [ha,hb,e] at h; omega
      exact ⟨c, a, 0, b, by omega, by omega, by rw [h]; ring, 0, by simp⟩
    exact ⟨b,c,0,a,by omega,by omega,by rw [h]; ring,0,by simp⟩
  exact ⟨a,b,0,c,by omega,by omega,by rw [h]; ring,0,by simp⟩

lemma not_equal_39 : ¬ ∃ x y w : ℕ, 39 = x^2 + y^2 + y^2 + w^2 ∧
    IsSquare ((x+3*y+13*y)*x*y*y) := by
  rintro ⟨x,y,w,h,hr⟩
  have hx : x ≤ 6 := by nlinarith
  have hy : y ≤ 4 := by nlinarith
  have hw : w ≤ 6 := by nlinarith
  interval_cases x <;> interval_cases y <;> norm_num at h hr <;>
    interval_cases w <;> norm_num at h

lemma good39 : Good 39 := ⟨2,3,1,5,by decide,by decide,rfl,12,rfl⟩

theorem strict_local_gap :
    (∀ m : ℕ, m ≠ 0 → ∃ x y w : ℕ, 0 < x ∧ 0 < y ∧ 0 < w ∧
      39 ≡ x^2 + y^2 + y^2 + w^2 [MOD m] ∧ ∃ a : ℕ, x*y*y = (x+3*y+13*y)*a^2) ∧
    (¬∃ x y w : ℕ, 39 = x^2 + y^2 + y^2 + w^2 ∧ IsSquare ((x+3*y+13*y)*x*y*y)) ∧
    Good 39 :=
  ⟨integral_ratio_congruence (by decide), not_equal_39, good39⟩


lemma nonexceptional {m : ℕ} (hm : 0 < m) (hs : Squarefree m) (h7 : m%8 ≠ 7) :
    Good m := by
  have h4 : ¬4 ∣ m := fun h => (by decide : ¬IsUnit (2:ℕ)) (hs (x:=2) h)
  obtain ⟨a,b,c,he⟩ := ThreeSquares.sum_three_sq_of_good (m:ℤ)
    (by positivity) (by omega) (by omega)
  apply good_of_three hm (a:=a.natAbs) (b:=b.natAbs) (c:=c.natAbs)
  zify
  simpa only [Int.natCast_natAbs, sq_abs] using he.symm

theorem squarefree_reduction :
    (∀ n : ℕ, 0 < n → Good n) ↔
      ∀ m : ℕ, Squarefree m → m%8 = 7 → DivisorCover m := by
  constructor
  · exact fun h m _ h7 => (divisor_criterion h7).mp (h m (by omega))
  intro h n hn
  obtain ⟨m,k,hm,hk,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  rw [← he]
  apply Good.scale _ hk
  by_cases h7 : m%8 = 7
  · exact (divisor_criterion h7).mpr (h m hs h7)
  · exact nonexceptional hm hs h7

end FourSquares13


namespace FourSquares13

lemma small_norm_good {D n : ℕ} (hn : n%8=7) (hd : D=6 ∨ D=14 ∨ D=22)
    (h : ∃ x y : ℤ, (n:ℤ) = x^2 + D*y^2) : Good n := by
  obtain ⟨x,y,hxy⟩ := h
  have e : n = x.natAbs^2 + D*y.natAbs^2 := by
    zify
    simpa only [Int.natCast_natAbs, sq_abs] using hxy
  have hy : 0 < y.natAbs := by
    by_contra! h0
    rw [show y.natAbs = 0 by omega] at e
    exact not_three hn x.natAbs 0 0 (by simpa using e)
  rcases hd with rfl | rfl | rfl
  · exact ⟨2*y.natAbs,y.natAbs,y.natAbs,x.natAbs,by omega,le_rfl,
      by rw [e]; ring,6*y.natAbs^2,by ring⟩
  · exact ⟨2*y.natAbs,3*y.natAbs,y.natAbs,x.natAbs,by omega,by omega,
      by rw [e]; ring,12*y.natAbs^2,by ring⟩
  · exact ⟨2*y.natAbs,3*y.natAbs,3*y.natAbs,x.natAbs,by omega,le_rfl,
      by rw [e]; ring,30*y.natAbs^2,by ring⟩

def EasyNorm (n : ℕ) : Prop :=
  Root 6 n ∨ Root 22 n ∨
  (Root 14 n ∧ ∃ a b : ℕ, n = a*b ∧ a%8 = 3 ∧ b%8 = 5)

lemma easy_good {n : ℕ} (hn : n%8=7) (h : EasyNorm n) : Good n := by
  rcases h with h6 | h22 | ⟨h14,a,b,rfl,ha,hb⟩
  · exact small_norm_good hn (Or.inl rfl) (diagonal_norm (.inl rfl) hn h6)
  · exact small_norm_good hn (Or.inr (.inr rfl)) (diagonal_norm (.inr rfl) hn h22)
  · exact small_norm_good hn (Or.inr (.inl rfl)) (mixed_norm ha hb h14)

theorem reduction :
    (∀ n : ℕ, 0 < n → Good n) ↔
      ∀ m : ℕ, Squarefree m → m%8 = 7 → ¬EasyNorm m → DivisorCover m := by
  rw [squarefree_reduction]
  constructor
  · exact fun h m hs h7 _ => h m hs h7
  intro h m hs h7
  by_cases he : EasyNorm m
  · exact (divisor_criterion h7).mp (easy_good h7 he)
  exact h m hs h7 he

end FourSquares13

namespace FourSquares13

def rowOK (n a : ℕ) : Bool :=
  let x := a % 256
  let y := a / 256 % 256
  let z := a / 65536 % 256
  let w := a / 16777216 % 256
  let r := a / 4294967296 % 1048576
  decide (0 < x ∧ z ≤ y ∧ n = x^2 + y^2 + z^2 + w^2 ∧
    (x + 3*y + 13*z)*x*y*z = r*r)

def rowsOK (a i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => rowOK (8*(i+k)+7) (a / (4503599627370496^k)) && rowsOK a i k

lemma row_sound {n a : ℕ} (h : rowOK n a) : Good n := by
  unfold rowOK at h
  dsimp only at h
  obtain ⟨hx,hzy,he,hr⟩ := of_decide_eq_true h
  exact ⟨_,_,_,_,hx,hzy,he,_,hr⟩

lemma rows_sound {i k a : ℕ} (h : rowsOK a i k) :
    ∀ j : ℕ, i ≤ j → j < i+k → Good (8*j+7) := by
  induction k with
  | zero => intro j hj hj'; omega
  | succ k ih =>
    rw [rowsOK, Bool.and_eq_true] at h
    intro j hj hj'
    by_cases he : j=i+k
    · rw [he]
      exact row_sound h.1
    exact ih h.2 j hj (by omega)

lemma append_blocks {i k l : ℕ}
    (hl : ∀ j : ℕ, i ≤ j → j < k → Good (8*j+7))
    (hr : ∀ j : ℕ, k ≤ j → j < l → Good (8*j+7)) :
    ∀ j : ℕ, i ≤ j → j < l → Good (8*j+7) := by
  intro j h1 h2
  exact (lt_or_ge j k).elim (fun h => hl j h1 h) (fun h => hr j h h2)
theorem block0 : ∀ j : ℕ, 0 ≤ j → j < 0+128 → Good (8*j+7) :=
  rows_sound (a := 0x1261b07070e000361f0303060002d1e0109050017a15060915000961d05050a0001e1f0303020000c1f010302000061f0101020020d160f0f05002d60f0b0b1600195160f0f030040502151507001e615090912001261907070e0024c0f07150e0002a1d020307000361d030306000c6150b1201000961b05050a0013b0e030f150001e1d0303020000c1d010302000061d010102002ee110f0f0a002140f070e13001261707070e000f017060f05002d6090b0b160020d120f0f050012c15050f0a000361b030306000961905050a0024c0907150e0000f1a010109002d6050b0b160000c1b010302000061b010102002d6010b0b16002ee0d0f0f0a001e60f090912002370a0915090024c0307150e0024c0107150e00036190303060020d0e0f0f050005417020709001261307070e0001e190303020000c190103020000619010102001ef0e090b0f000211601030b001e60b090912002ee070f0f0a000961505050a00036170303060012c0f050f0a001e6090909120010e130909060001e170303020000c170103020000617010102001ef0a090b0f001260f07070e000961305050a00015160303010003615030306001e6010909120020d020f0f050012c0b050f0a001260d07070e0000c150103020000615010102000961105050a0012c09050f0a0010e0f09090600036130303060000f120101090012c07050f0a0003f120307030001e13030302000960f05050a00006130101020012c03050f0a0006c0f0309060003611030306000f007060f05000210e01030b000960d05050a0001e11030302001260307070e00006110101020002a0f020307000360f030306000960b05050a0003f0e030703000540b0207090006c0b0309060000c0f010302000060f010102000360d030306000150e0303010006c09030906000960705050a0001e0d0303020000c0d010302000060d0101020003f0a030703000960305050a000960105050a0001e0b0303020003609030306000060b010102000150a0303010002a0702030700036070303060000c09010302000060901010200036050303060001e07030302000360303030600006070101020001e050303020000c0501030200006050101020000c0301030200006030101020000601010102) (by decide +kernel)

theorem block128 : ∀ j : ℕ, 128 ≤ j → j < 128+128 → Good (8*j+7) :=
  rows_sound (a := 0x1e2d0303020000c2d010302000062d010102006c611111122000a827021507001e627090912000962b05050a0041a150a0f23005ac110b2116001262907070e000f029060f05006c60f111122002d6230b0b16000e72a070709000bd2a0909030017a25060915005ac0f0b21160024c2307150e000362b030306000212a01030b000262701021300546170f0f1e0012c27050f0a0000c2b010302000062b0101020000f2a0101090041a110a0f23000962905050a0014a250f0f02001262707070e0006c29030906002b51e0b1b0700546150f0f1e006c6071111220024c2107150e0028b1a091f07006c605111122002fd220f1109003f61b0d0d1a0003629030306002221d1515020012c25050f0a001e623090912005ac030b21160000c29010302000062901010200627020f230f000962705050a001262507070e00054270207090006c27030906003f6190d0d1a0020d220f0f05000e726070709000bd26090903004051a15150700465121919050076205151e0f0002a270203070003627030306002d61d0b0b160041a030a0f230041a010a0f23003f6170d0d1a0000c270103020000627010102000962505050a002ee1f0f0f0a002371e0915090006c250309060020a17061d09000a11e071701005460b0f0f1e0001526030301002d61b0b0b16001e61f0909120012c21050f0a00546090f0f1e00036250303060024c1b07150e000c61f0b120100546070f0f1e0001e25030302001262107070e0000625010102005be1115150e00546030f0f1e002d6190b0b160017a1706071b000e722070709001e61d0909120003f220109090012c1f050f0a003f6110d0d1a0014a1d0f0f020010e210909060003623030306002fd1a0f11090002d22010905001261f07070e0001e23030302000962105050a00006230101020003f22030703001e61b0909120002d22050501005be0b15150e0012c1d050f0a003f60d0d0d1a0001522030301002d6150b0b16003cc05091b120020d1a0f0f050003621030306001261d07070e0024c1507150e000a819021507000961f05050a0000c210103020000621010102002d6130b0b160012c1b050f0a000bd1e090903003f6070d0d1a00156130313120024c1307150e003f6050d0d1a004050a151507) (by decide +kernel)

theorem block256 : ∀ j : ℕ, 256 ≤ j → j < 256+128 → Good (8*j+7) :=
  rows_sound (a := 0x41a270a0f23005ac250b2116002f42b06151b004052e151507003f62d0d0d1a000063701010200e2e132121160087015122d0f008761d1313260000f36010109007ec190d271a003cc2b091b120020d320f0f050002d36050501000963505050a0012c33050f0a001292a030921002d62f0b0b16005be2b15150e005ac230b21160023726031b1b001562f031312001263307070e001e631090912000e12e031b0500546270f0f1e00036350303060014a310f0f02000c6310b12010017a2d06071b0001e35030302006c6211111220000635010102007ec150d271a0010e330909060087619131326005ac210b21160041a230a0f2300a560b15152a002ee2f0f0f0a000963305050a0097e1f1b1b12000543302070900a560915152a00546250f0f1e0024c2d07150e000a82f021507001263107070e00e2e052121160046502052d1900a560515152a00e2e01212116000363303030600a560115152a0041a210a0f23000213201030b009ed1221210b0000c3301030200006330101020010e31090906007ec0f0d271a0017a2d060915002d62b0b0b160003f320307030012c2f050f0a000963105050a001ef2e090b0f003f6270d0d1a00876131313260001532030301001e62d090912001262f07070e009ed0e21210b007ec0b0d271a0014a2d0f0f02000c62d0b1201006c61b1111220003631030306007ec090d271a00546210f0f1e0046522191905005ac1b0b21160000c310103020000631010102009ed0a21210b008760f131326003f6250d0d1a0012c2d050f0a0024c2907150e000962f05050a006271a0f230f000542f020709001e62b090912002732a0b1309001262d07070e005461f0f0f1e009ed0221210b002f42106151b008760b1313260041a1b0a0f230002a2f020307000362f0303060004827011b02002d6270b0b16003f6230d0d1a0001e2f0303020000c2f010302000062f0101020024c2707150e0012c2b050f0a005461d0f0f1e0003f2e030703000962d05050a001e62909091200627160f230f0006c2d030906001262b07070e005ac150b2116000c6290b12010013b26030f15001770605052d003f6210d0d1a002d6250b0b160040522151507000362d030306002ee270f0f0a00156250313120024c2507150e) (by decide +kernel)

theorem block384 : ∀ j : ℕ, 384 ≤ j → j < 384+128 → Good (8*j+7) :=
  rows_sound (a := 0x6c3f030906000263d010213013ce1327271a0012c3d050f0a009ed2a21210b00d8c03113322007ec290d271a003f6370d0d1a002ee3b0f0f0a000363f030306001263d07070e013ce1127271a0080a1f0e153100a8c1d0f2d1e0000c3f010302000063f010102001e63b09091200c0f1a15311500546330f0f1e006c62f1111220024c3907150e0000f3e01010900ea60d1919320003f3e03070300c661b17172e0002d3e050501007ec270d271a00a8c1b0f2d1e000963d05050a000153e030301000543d02070900876291313260020d3a0f0f0500ea609191932003f6350d0d1a00084390116090097e2d1b1b1200c661917172e006272e0f230f0002a3d020307000363d030306013ce0727271a006c62d111122002d6370b0b16009ed2621210b001e639090912000063d010102005ac2d0b21160024c3707150e00c661717172e00ddd1627270d008762713132600a8c170f2d1e0020d360719090080a190e1531006a52e1b1b09002e22b0929060036b2a051923000963b05050a00e2e1f212116003f6330d0d1a00a561f15152a0012c39050f0a007ec230d271a006c62b111122002ee370f0f0a0080a170e1531005462f0f0f1e0015936050917001263907070e000363b0303060003f3a0109090023736091509001e6370909120001e3b0303020000c3b010302000063b010102005be3115150e0002d3a01090500c661117172e007ec210d271a0010e3909090600a8c110f2d1e0040532151507000d239070a05003f6310d0d1a00ddd0e27270d000963905050a0087623131326000153a030301005462d0f0f1e0017a35060915002ee350f0f0a004651a052d1900c660d17172e001fb36090d0d002d6330b0b16001263707070e00ddd0a27270d0003639030306001e6350909120024c3307150e0033902050f3700a561915152a0000c39010302000063901010200ddd0627270d0006332031b0100a8c090f2d1e003f62f0d0d1a005ac270b2116007ec1d0d271a005462b0f0f1e00e2e1721211600c660317172e000963705050a00084330116090012c35050f0a0006c3703090600297260d2703002d8330d0e0d002d6310b0b160080a090e1531003a223051e1f001263507070e007ec1b0d271a001e6330909120003637030306) (by decide +kernel)

theorem block512 : ∀ j : ℕ, 512 ≤ j → j < 512+128 → Good (8*j+7) :=
  rows_sound (a := 0xea6251919320012c45050f0a011161b1b1b360003647030306013ce2527271a010ec05133926005463d0f0f1e010ec03133926001264507070e0000647010102002ee430f0f0a0097e391b1b1200c662b17172e003de2b05360f00d8c1f11332201116191b1b36001773605052d003f63f0d0d1a001e643090912007ec330d271a0010e45090906002d6410b0b16005ac390b2116000d245070a05002f43d06151b0001546030301000964505050a01116171b1b3600054450207090006c45030906014821723321900e2e2f212116000d24305051200a562f15152a003de2905360f00ea621191932005463b0f0f1e0002a4502030700036450303060097e371b1b12009ed3221210b0036b36051923001264307070e0000c450103020000645010102006c637111122006271a052d2d002df1a07073f003f63d0d0d1a00c0f26153115005ac370b2116001e641090912000483f011b02002d63f0b0b160010e43090906013ce1f27271a00a562d15152a01116111b1b360024c3f07150e00a32291d2d0a000964305050a0013b3e071b0300054430207090006c43030906000e13e031b0500546390f0f1e00ea61d191932000633e031b010012c41050f0a0087631131326005be3b15150e0002a430203070003643030306000e742070709000bd42090903001264107070e0001e430303020000c43010302000064301010200d8c1511332200ea61b191932012750e2d2d0f0002d42010905001e63f090912002d63d0b0b1600c0f22153115000234201050701116071b1b36009ed2e21210b0024c3d07150e00c662317172e007ec2d0d271a01116031b1b36000964105050a00ddd2227270d0041a350a0f230006c4103090600e2e29212116006c63311112200a562915152a0012c3f050f0a01275062d2d0f001953e0f0f03005ac330b21160002a41020307000364103030600d8c0f113322001263f07070e000f03f060f050001e410303020000c410103020000641010102001293a030b1b007ec2b0d271a001e63d09091200297320d2703008762d1313260097e311b1b1200627320f230f00a562715152a00546350f0f1e0041a330a0f23000d23f070a05006c63111112200d8c09113322000963f05050a00ea613191932005be3715150e) (by decide +kernel)

theorem block640 : ∀ j : ℕ, 640 ≤ j → j < 640+128 → Good (8*j+7) :=
  rows_sound (a := 0x10ec21133926008763f13132600a563b15152a005be4715150e001e64b090912000154e0303010018f2a01133f007ec3d0d271a000964d05050a00d8c2d1133220080a370e1531002d6490b0b160008429010342012752a2d2d0f00627420f230f00156490313120024c4907150e013b61f1d1d3a000d24b050512016860f1f1f3e000364d0303060012c4b050f0a002f44506151b006c6411111220020d4a0f0f050000c4d010302000064d010102013ce2f27271a001264b07070e00e2e39212116001ef4a090b0f00a563915152a008763d131326002ee490f0f0a01482272332190089d3a2323070017a4706071b01686091f1f3e00546430f0f1e00405461515070010e4b090906001e6490909120067233091932000d24b070a0501686051f1f3e010ec1b133926000964b05050a002d6470b0b16000544b0207090006c4b03090601116251b1b3600156470313120024c4707150e01275262d2d0f00ddd3227270d006c63f111122002f44306151b017b50e333311000364b03030600a563715152a005ac3f0b2116000e74a070709008763b1313260000c4b010302000064b010102001264907070e007ec390d271a000214a01030b00ea62b191932017b50a333311010ec1713392600546410f0f1e00d8c271133220000f4a01010900a8c310f2d1e0003f4a0307030012942030921001e6470909120041a3f0a0f23002df2607073f003f6430d0d1a010ec15133926002d6450b0b16000964905050a00e2e3521211601116211b1b36006c63d1111220024c4507150e0080a310e153100ea629191932004ec39071e230087639131326013b6131d1d3a013ce2927271a0012c47050f0a00036490303060020d460f0f050021445070e13003cc41091b120001e490303020000c49010302000064901010200ddd2e27270d005463f0f0f1e002ee450f0f0a005be4115150e002d8450d0e0d0040542151507010ec0f13392600ea6271919320097e3b1b1b12000a845021507001e645090912003f6410d0d1a0062722052d2d010ec0d133926002d6430b0b16000c6450b120100c662d17172e000964705050a00156430313120024c4307150e013b60b1d1d3a003cf2e2727010168f1a23232d00d4a0b121b3f00d8c21113322013b6091d1d3a) (by decide +kernel)

theorem block768 : ∀ j : ℕ, 768 ≤ j → j < 768+128 → Good (8*j+7) :=
  rows_sound (a := 0x21451070e13019861921214200e2e4321211600c663f17172e00a564315152a007ec450d271a00a8c3f0f2d1e002ee510f0f0a003b13e03232d006511a07154d0010e53090906010ec2d133926013b62d1d1d3a006c64911112200ddd3e27270d001e651090912000965305050a0046542052d19005ac490b21160006c53030906005be4d15150e00ea63919193201686231f1f3e021de19333322005464b0f0f1e002d64f0b0b1601d9d0a3939130002a530203070003653030306017b5263333110087645131326004bf0e0909510012c51050f0a0000c53010302000065301010200e2e412121160041a490a0f2300a564115152a01d9d02393913001265107070e015451a37370b0020d4e071909000874e03031b0198611212142002224d1515020000f52010109014ac19153f2a002ee4f0f0f0a0021c4d0a1b05006c6471111220008431010342019860f212142004654a1919050001552030301005ac470b2116001e64f090912021de13333322000965105050a019860d21214200054510207090006c5103090600546490f0f1e007622f06312d000a14e071701002d64d0b0b1600d8c33113322003f64b0d0d1a00a8c3b0f2d1e0002a510203070003651030306016861d1f1f3e00834390a232d0012c4f050f0a011162f1b1b360000c51010302000065101010200ea6351919320089d2e2d31030198603212142001264f07070e013ce3527271a0080a3b0e15310081f4615151b001fb4e090d0d006c6451111220017a4d060915002ee4d0f0f0a01a5e272d2d1e003cc49091b12005ac450b211600d8c31113322006a5461b1b09001774205052d00c663917172e001e64d090912004054a151507011162d1b1b36000964f05050a00e2e3d212116000544f02070900a563d15152a021de01333322002d64b0b0b16003f6490d0d1a007ec3f0d271a013ef1e1b3f1b013ce3327271a0024c4b07150e0002a4f020307000364f0303060080a390e15310012c4d050f0a013b6231d1d3a0001e4f0303020000c4f010302000064f0101020168f2a23232d0036b42051923001264d07070e000214e01030b01686151f1f3e00c663717172e0002d4e010905005ac430b2116003cc47091b12017b51a333311000234e01050700ea631191932) (by decide +kernel)

theorem block896 : ∀ j : ℕ, 896 ≤ j → j < 896+128 → Good (8*j+7) :=
  rows_sound (a := 0x1cb61d23234600c0f46153115000235a01050701686311f1f3e001774e05052d0002d5a05050101dc706214d21018cc1b17452e0017a57060915000155a03030100ddd4627270d002d8570d0e0d008764d13132601014270e313f01cb61b232346000965905050a02a4e0b393926001e6570909120006c59030906021de29333322018cc1917452e003cc53091b1200d8c3f113322000ee510111220046552191905007ec4b0d271a0002a590203070003659030306005be5315150e0036b4e051923002d6550b0b160001e5903030200c664517172e00006590101020012c57050f0a00546510f0f1e003f6530d0d1a000bd56030715019e61f1a412d01cb6172323460020d560f0f05001265707070e011163b1b1b36018cc1517452e00b132a092d3f00d4a35121b3f001ef56090b0f001fb56090d0d007624f151e0f0080a450e1531008764b1313260017a55060915009ed4a21210b00d8c3d1133220198623212142006f9460f0f310089d32073f23006f63d213603021de25333322000965705050a001e65509091200e2e472121160006c5703090600a564715152a01770171e4b19013da0d16214d006c64d111122010ec33133926013b6331d1d3a01cb611232346018cc0f17452e0003657030306002d6530b0b16017b52e3333110148239233219005464f0f0f1e0000c570103020000657010102000bd560909030003f5601090901a5e332d2d1e014ac25153f2a01d9d1a39391300d8c3b113322001265507070e013da0316214d013da0116214d0087649131326018cc0917452e0041a4d0a0f2300ea63d1919320003f56030703010ec31133926013b6311d1d3a002ee530f0f0a01cb6092323460010e55090906018cc0317452e00a564515152a00c664117172e0168f3623232d000a853021507000965505050a004a435090b42006c64b11112201cb60123234601d9d163939130087045122d0f015452237370b005ac4b0b211600bf43b113619004a42f03421b00d8c39113322002d6510b0b160003655030306017700b1e4b19019861b212142003f64f0d0d1a0024c5107150e0000c550103020000655010102000bd52030715003a249051e1f00876471313260020d520f0f0501275362d2d0f001265307070e0041a4b0a0f23) (by decide +kernel)

theorem block1024 : ∀ j : ℕ, 1024 ≤ j → j < 1024+128 → Good (8*j+7) :=
  rows_sound (a := 0x845d01160900a565115152a01cb62b23234601d4c15194b32013da2916214d000965f05050a021de35333322000545f020709023a60527274e00c0f22073f3f001e65d090912023a60127274e0041a570a0f2301d4c13194b3200c664d17172e02c371231313f00d8c47113322000365f03030600627560f230f001955a031b0f00876531313260001e5f0303020000c5f010302000065f010102010ec3f133926013b63f1d1d3a002d65b0b0b160012c5d050f0a00d4a3f121b3f014ac35153f2a01d4c0f194b320024c5b07150e006c655111122001b34e011d2d001265d07070e003f6590d0d1a007ec510d271a00546570f0f1e000235e01050700e2e4f21211600a324d1d2d0a00a564f15152a0020a59061d0901cb62723234601116431b1b36000155e0303010010e5d090906020161925254a01d4c09194b32000d25d070a0501db50e41410d00d8c45113322000965d05050a00ea64719193202a4e1d3939260006c5d030906001e65b09091201d4c03194b3201d4c01194b32019862f2121420014a5b0f0f02008765113132601cb6252323460002a5d020307000365d030306028320d31462300ddd4a27270d00834490a232d0001e5d0303020000c5d010302000065d010102002d6590b0b16007624909321b0012c5b050f0a006c6531111220013b5a0515070024c5907150e01116411b1b3600e2e4d212116003f6570d0d1a001265b07070e021de2f333322019862d2121420283205314623004a45309162100d8c43113322013b63b1d1d3a01770251e4b1900ea64519193200c664917172e018cc2117452e00e3d422d2d0900a8c490f2d1e002ee590f0f0a013da1f16214d000d25b070a05003a251051e1f01cb621232346000965b05050a002df4207073f0242d063f3f15001e65909091200627520f230f00834470a232d019862b21214201770231e4b1901686331f1f3e003cc55091b12007624709321b011163f1b1b36000365b0303060040556151507014823f23321901cb61f232346010ec39133926002d6570b0b16000065b010102000e75a07070900a564b15152a020160725254a0024c5707150e018cc1d17452e003f6550d0d1a02a4e11393926020160325254a001265907070e013ce4327271a014ac2d153f2a) (by decide +kernel)

theorem block1152 : ∀ j : ℕ, 1152 ≤ j → j < 1152+128 → Good (8*j+7) :=
  rows_sound (a := 0x20162d25254a0222c051b513601d9d3a39391300a565715152a00006650101020041a5d0a0f23014821d19195a0015653030639001775a05052d027660929295201cb6352323460012c63050f0a014ac3f153f2a002d6610b0b1600e854a151b3b01d4c25194b320276605292952005be5f15150e001266307070e00876591313260020d620f0f050046556052d1900c665317172e02b650245451700717020b0b63003f65f0d0d1a001ef62090b0f001fb62090d0d006c65b111122018cc3317452e005465d0f0f1e00ea64f1919320020a5f061d09005ac5b0b2116023a61d27274e002ee610f0f0a000966305050a006f64d213603007ec570d271a0006c6303090600b133e092d3f00834510a232d013da3116214d001e66109091200e2e55212116003b61b050a5f00a565515152a0002a630203070003663030306017b54233331101d4c21194b320041a5b0a0f230242d263f3f150000c630103020000663010102001955e031b0f02a4e2b3939260198639212142000bd62090903004055e1515070012c61050f0a002d65f0b0b16004ec57071e230087657131326005be5d15150e001565f0313120024c5f07150e001266107070e009ed5621210b0000f6201010900ea64d19193200d8c4b113322003f65d0d0d1a006c659111122013ce4d27271a006a55a1b1b09005465b0f0f1e0001562030301005ac590b21160010e610909060080a510e1531007ec550d271a020162525254a002ee5f0f0f0a023a61527274e000966105050a00e2e53212116010ec4313392600a565315152a013da2d16214d01db51e41410d001e65f0909120021c5d0a1b0500c0639093936016863d1f1f3e01d4c1b194b320002a610203070003661030306003a257051e1f02c371a31313f020162325254a018cc2d17452e0000c610103020000661010102000d2530303320108b120b374d0087655131326021de37333322002d65d0b0b1600c0f4e15311501d9d32393913023a60f27274e01986352121420024c5d07150e004835209310b001265f07070e0020d5e0f0f05006c657111122003f65b0d0d1a004835a0b1519010ec4113392600546590f0f1e005ac570b2116007ec530d271a016863b1f1f3e0020a5b061d09003b609050a5f0010e5f090906) (by decide +kernel)

theorem block1280 : ∀ j : ℕ, 1280 ≤ j → j < 1280+128 → Good (8*j+7) :=
  rows_sound (a := 0x1116531b1b36000156a030301000ee63011122020163725254a0135609375a050010e69090906003f6650d0d1a02b652245451700717220b0b63008765f131326002345d122f01000966905050a0222c1f1b5136002ee670f0f0a00546630f0f1e006c661111122009ed5e21210b018cc3d17452e02b56052b2b56007cb6215151902b56032b2b56001e6670909120002a69020307000366903030601cb63d2323460014a670f0f0201014430e313f027661f2929520000c6901030200006690101020198643212142007ec5d0d271a01bba171a275b01275522d2d0f003b142055107010ec4d13392600ea655191932017b54a3333110012c67050f0a02b651e45451700e2e5b21211601116511b1b36002d6650b0b1601bba151a275b001775e05052d001266707070e000f067060f050024c6507150e0020d660f0f05017703d1e4b1900195660f0f0300e3d522d2d09021de4333332201bba131a275b01cb63b232346001fb66090d0d003f6630d0d1a01686471f1f3e0062752052d2d033ae213f3f2a00e3d2e09512d01d4c2d194b3201bba111a275b000966705050a002ee650f0f0a00c665717172e0006c6703090602b651a454517005ac5f0b2116027661929295201d9d3e393913000a865021507001e665090912010ec4b133926013b64b1d1d3a0003667030306018cc3917452e023a62727274e00ea6531919320001e670303020000c67010302000066701010200d8c5111332201cb639232346007625f151e0f00e2e59212116000bd6609090300a565915152a01bba091a275b0012c65050f0a003cc61091b120040562151507002d6630b0b160108b260b374d006275e0f230f019863f212142001266507070e0024c6307150e01bba011a275b0003f660307030012962030b1b0002d66050501008765b131326014822119195a018cc3717452e003f6610d0d1a0018f520115390021463070e1300c665517172e017b546333311006c65d111122005465f0f0f1e00717120b0b63012754e2d2d0f000966505050a005ac5d0b211600054650207090006c6503090600d89460f233f00ea651191932011164d1b1b36000a863021507001e663090912013ce5127271a01d4c27194b320002a65020307000366503030602b650e454517) (by decide +kernel)

theorem block1408 : ∀ j : ℕ, 1408 ≤ j → j < 1408+128 → Good (8*j+7) :=
  rows_sound (a := 0x21de4d333322010ec55133926013b6551d1d3a03dfe1945452e015454e37370b00d4a55121b3f031832a2d414102f76092d2d5a0242d3e3f3f150276c151d573a0002d6e01090500c665f17172e010144b0e313f020163f25254a001266d07070e007ec630d271a019864b212142023a63727274e001566b0313120024c6b07150e0037b4a095103000156e03030101cb645232346014ac4d153f2a001296a030b1b00d4a451215510010e6d090906033450e4b4b190276c111d573a00a566115152a00ddd5e27270d003f6690d0d1a000966d05050a0013b6a071b03000546d020709016864f1f1f3e01d4c39194b32013da4316214d0097e651b1b12033450a4b4b19008766313132600546670f0f1e01dc73e214d2101116571b1b36000366d03030603dfe1145452e014825723321903345064b4b19009ed6221210b0000c6d010302000066d01010203345024b4b190023766031b1b01986492121420276c091d573a01bba251a275b01cb64323234600c0f3e073f3f00c665d17172e02b652a45451703dfe0d45452e0012c6b050f0a0203a154b4b0a0276c031d573a007ec610d271a027662929295201d9d46393913002d6690b0b16001266b07070e000f06b060f05023a63327274e02b56192b2b560024c6907150e01bba231a275b016864d1f1f3e005be6715150e004656619190500a565f15152a02a4e3d393926001fb6a090d0d0010e6b090906013ce5927271a018cc4117452e003f6670d0d1a00d8c57113322013b6511d1d3a000966b05050a0135615375a050097e631b1b12008766113132601bba211a275b01d4c35194b3200546650f0f1e000d25f030332006c663111122023a63127274e029970e275b27001e669090912000366b030306005ac630b211600717260b0b630278d024b4b0f0001e6b030302020163925254a000066b010102003de5b05360f01bba1f1a275b00a8c5b0f2d1e02a4e3b393926000e76a070709000bd6a090903021de47333322016864b1f1f3e02b56112b2b560012c69050f0a0019566031b0f0299706275b2701d4c33194b320002d6a010905002d6670b0b160299702275b27001266907070e02766232929520003f6a03070300a565d15152a013b64f1d1d3a005be6515150e00d8c55113322) (by decide +kernel)

theorem block1536 : ∀ j : ℕ, 1536 ≤ j → j < 1536+128 → Good (8*j+7) :=
  rows_sound (a := 0x1776a05052d02b562f2b2b560276c271d573a0002a73020307000367303030600e2e67212116033c6032f2f5e001e6710909120001e7303030202f76212d2d5a00006730101020014a710f0f02000c6710b1201013ef020951510203a2b4b4b0a0087669131326006c66b111122000e772070709000bd7209090300ea66119193200834630a232d005ac6b0b21160002671010213013ce6127271a02b562d2b2b5602766372929520002d720109050198651212142029972a275b2701bba331a275b00d8c5f113322001267107070e000f071060f05002d66f0b0b16006f65f213603018cc4b17452e011165d1b1b36003cc6d091b120024c6f07150e0276c231d573a01686551f1f3e02a4e4739392600c666317172e013b6591d1d3a005be6d15150e00a8c630f2d1e02b562b2b2b56002976a0d2703002146f070e13000967105050a006276a0f230f0089d66232307003f66d0d0d1a017b55633331102f761b2d2d5a002ee6f0f0f0a0276c211d573a002d86f0d0e0d00a566515152a0080a630e15310002a71020307000367103030600ddd6227270d001e66f090912005466b0f0f1e0001e710303020000c7101030200006710101020299726275b27006c6691111220283241314623013ce5f27271a014ac51153f2a033ae373f3f2a005ac690b21160171b060d415b020164325254a00d8c5d113322027663329295201cb6492323460012c6f050f0a006f65d213603011165b1b1b36003cf622727010089d56073f230278d224b4b0f010ec57133926001266f07070e002d66d0b0b16021de4f33332202f76152d2d5a00c666117172e0020d6e0f0f050024c6d07150e00a8c610f2d1e02b6532454517013da4716214d01a9429123f51005be6b15150e0010e6f09090602f76132d2d5a0276c1b1d573a010144d0e313f027663129295203dfe1d45452e000966f05050a003f66b0d0d1a000546f02070900a566315152a020164125254a002ee6d0f0f0a004836a0b1519014ac4f153f2a0020a6b061d0900ea65d19193201cb6472323460002a6f020307000366f030306001e66d09091203345164b4b1901068010a6923006c6671111220000c6f010302000066f01010202b56232b2b560203a1f4b4b0a005ac670b211601116591b1b36) (by decide +kernel)

theorem block1664 : ∀ j : ℕ, 1664 ≤ j → j < 1664+128 → Good (8*j+7) :=
  rows_sound (a := 0x3bcd1651511b017b55e3333110041a710a0f23000967705050a005be7315150e018cc5317452e0006c77030906021de593333220046572191905013ef5e1b3f1b01d9d56393913007ec6d0d271a003f6730d0d1a00ce409056e2d0002a77020307000367703030600129720b210100c666917172e033ae433f3f2a02d0c1b1f5d3e001e67509091200006770101020203a354b4b0a0148263233219020164d25254a01014570e313f009e70a0d0d7500546710f0f1e00e2e6b212116019865721214200a566b15152a0003f76010909010ec5f133926013b65f1d1d3a0080a690e1531006c66f111122008766d1313260012c75050f0a024ea091e2d69008706b122d0f005ac6f0b21160000f7601010902f762b2d2d5a033452e4b4b19001267507070e01a5e5f2d2d1e018cc5117452e01bba3b1a275b002d6730b0b1600015760303010018f6201133f0222c3d1b5136013ce6527271a01cb65123234602b56352b2b5602d0c151f5d3e023a64527274e033c6192f2f5e02a4e4d393926000d275070a050242d4a3f3f1500d8c63113322000967505050a02f76292d2d5a0299732275b270006c75030906027663d2929520276c2d1d573a01d4c47194b32003f6710d0d1a002ee730f0f0a000ee6f01112201986552121420493e014b4b3200036750303060089d6a23230701bba391a275b000a873021507001e6730909120000c75010302000067501010201686591f1f3e02d0c0f1f5d3e005466f0f0f1e0097e6d1b1b120022271151502018cc4f17452e006a56e1b1b0901275220f23690276c2b1d573a006c66d111122007cb6e15151901a5e5d2d2d1e01cb64f23234601d9d523939130012c73050f0a027663b2929520203a2f4b4b0a00ea663191932020164925254a02d0c091f5d3e013ef5a1b3f1b001267307070e01d4c45194b3202d0c071f5d3e002d6710b0b1603dfe2b45452e033c60f2f2f5e0020d720f0f0502d0c031f5d3e0024c7107150e004bf52090951029972e275b270041a6d0a0f23019865321214202b653a454517007173a0b0b63011165f1b1b36007ec690d271a0125a4512571b000967305050a003de6505360f0005473020709023a64127274e0089d5a073f23003f66f0d0d1a013b65b1d1d3a03345264b4b19) (by decide +kernel)

theorem block1792 : ∀ j : ℕ, 1792 ≤ j → j < 1792+128 → Good (8*j+7) :=
  rows_sound (a := 0x20d7a0f0f0500c7867263907001957a0f0f0300156790313120024c7907150e02b56412b2b5601d4c51194b3202d0c2b1f5d3e003cc77091b12000d271030332000967b05050a01cb659232346000547b0207090006c7b030906013b6651d1d3a033453a4b4b19008346d0a232d032cd16555511010145d0e313f000847901160900ea66b191932002ee790f0f0a000367b030306003f6770d0d1a013ce6b27271a0108b4e0b374d0001e7b0303020000c7b010302000067b010102001e67909091203dfe3b45452e0375f062d692d020165325254a017b56233331102832513146230375f022d692d00d8c6911332202b563f2b2b5600c666d17172e0003f7a01090900546750f0f1e03846193131620276c391d573a000217a01030b03bcd2251511b0041a63023f230012c79050f0a01116671b1b36018cc5717452e00a566f15152a006c67311112202b654645451700717460b0b63001267907070e009e71e0d0d7501cb657232346024ea1f1e2d69000157a030301002f47506151b002d6770b0b160168f6623232d0036b72051923012b461152a39010ec63133926013b6631d1d3a0010e7909090602a4e53393926003cc75091b12019865b21214200507720d270b0276c371d573a000967905050a0012976030b1b00ea6691919320384613313162007626b09321b023a64b27274e013ce6927271a001ce6d01212a013da5516214d0017a77060915002ee770f0f0a003f6750d0d1a0003679030306007ec6f0d271a01d4c4d194b3200627720f230f0001e790303020000c790103020000679010102021de5b333322038460f31316200c666b17172e0014a770f0f020081f7215151b00a8c6b0f2d1e0493e1d4b4b320276c351d573a00546730f0f1e002e271092906010682f0a692302f76312d2d5a02d0c211f5d3e006a5721b1b0900a566d15152a00c0f6a1531150012c77050f0a006c671111122004ec6f071e23008766f131326033c6232f2f5e002df6607073f005ac710b2116001267707070e00ddd6a27270d0171b2a0d415b0384605313162000bd76030715002d6750b0b1603846013131620020d760f0f050278d364b4b0f00195760f0f030024c7507150e001684f015a0500ea667191932009e7120d0d7502b56392b2b56) (by decide +kernel)

theorem block1920 : ∀ j : ℕ, 1920 ≤ j → j < 1920+128 → Good (8*j+7) :=
  rows_sound (a := 0x27b40d164d63006c67911112200d8c6f11332200ce42f056e2d002d67d0b0b16001297a011b1b00a567515152a008767713132601d4c57194b320024c7d07150e044fd1257571d027b409164d630027675070732000967f05050a0033972050f37003cc7b091b12011166d1b1b36000846d010342027b405164d6303cf619333366009ed7621210b027b401164d630330c1f216342021b112192d730002a7f020307000367f030306044fd0e57571d002df6e07073f021de633333220001e7f030302003f67b0d0d1a000067f01010203dfe4345452e02f763f2d2d5a001e67d09091201bba4b1a275b02832573146230384629313162010ec6913392600ea66f191932033c6352f2f5e007ec750d271a03cf615333366013ce6f27271a04ab5224b552d006516207154d023a65327274e000217e01030b01cb65d23234600546790f0f1e044fd0257571d0012c7d050f0a01686651f1f3e0493e2f4b4b32000237e01050700c667117172e001a772011b2f0384627313162001267d07070e000f07d060f05016e34e1b5d15006c67711112200e2e73212116033f41b23465f00a567315152a02a4e59393926002d67b0b0b16001957a031b0f0203a434b4b0a03cf60f333366011166b1b1b360024c7b07150e0080a710e1531024ea2b1e2d69009e72a0d0d75020165725254a000967d05050a021de61333322000547d0207090006c7d0309060276c3f1d573a002147b070e1303cf60b333366033453e4b4b19027664b292952013ef3209515101d9d5e393913023a65127274e000367d0303060046572052d19010ec67133926003f6790d0d1a0001e7d0303020000c7d010302000067d010102000a87b021507001e67b09091203cf601333366013ce6d27271a007ec730d271a02b56432b2b5603057462d374b01686631f1f3e019865f21214204ab51a4b552d01332573f3f060222c491b513602b654a45451701bba471a275b00546770f0f1e01dc756214d2100c666f17172e002377a0915090012c7b050f0a00a8c6f0f2d1e033c62f2f2f5e0017a7906071b01545320b6337020165525254a00e2e71212116001267b07070e00a567115152a00bf45711125501116691b1b360087673131326005ac750b2116003396e050f37002d6790b0b16) (by decide +kernel)

theorem block2048 : ∀ j : ℕ, 2048 ≤ j → j < 2048+128 → Good (8*j+7) :=
  rows_sound (a := 0x23a65b27274e01d4c5d194b32009e73a0d0d75041d61735356a010ec6f133926002d6810b0b16006c67d111122033454a4b4b1900d4a6f121b3f00c667717172e0024c8107150e005ac7d0b2116000968305050a00e2e79212116008767b13132600a567915152a0203a4d4b4b0a00d8c73113322003cc7f091b12005cd7609370f0021481070e13020165f25254a0396c09236946033c63f2f2f5e0003683030306018cc6317452e014ac69153f2a02f76472d2d5a009ed7a21210b0000c8301030200006830101020396c0323694601cb663232346003f67f0d0d1a00ddd7627270d001e681090912014827123321901068450a69230276c491d573a0222c531b5136000c6810b1201041d60f35356a000bd82090903002df7207073f001297e030921023a65927274e01bba511a275b01d4c5b194b3202b564d2b2b56000d28105051203846333131620493e394b4b320012c81050f0a0000f82010109005467d0f0f1e021de67333322001777a05052d0002d82050501013ce7327271a001268107070e013b66d1d1d3a000158203030102f76452d2d5a041d60735356a003f07712310300a5659315102041d60535356a02c375a31313f006c67b111122002d67f0b0b16002ca7706330700a8c750f2d1e03cf623333366005ac7b0b21160024c7f07150e0087679131326029974a275b27000968105050a014ac67153f2a02b65524545170006c8103090601cb66123234600f991e0b2179027b417164d630198665212142017b56a33331102b564b2b2b56012fc5f1e510f02d0c391f5d3e00036810303060017a7f060915002ee7f0f0f0a01d4c59194b320001e810303020000c810103020000681010102003f67d0d0d1a0020d7e071909000877e03031b001e67f09091200f5d6e171b390046576052d1902a4e5d3939260014a7f0f0f02015456637370b03cf61f333366021de65333322024ea331e2d69004a46b03421b0276c451d573a007ec770d271a00ea671191932001597e050917033c6392f2f5e013b66b1d1d3a013ce7127271a005467b0f0f1e0330c2321634201d9d62393913000a17e07170103cf61d333366027b40f164d63038462d313162001267f07070e000f07f060f0501bba4d1a275b00c667317172e0203a474b4b0a) (by decide +kernel)

theorem block2176 : ∀ j : ℕ, 2176 ≤ j → j < 2176+128 → Good (8*j+7) :=
  rows_sound (a := 0x18cc6917452e0010e87090906002d6850b0b1601db5120d754101bba591a275b00ea679191932009e7420d0d75000968705050a027665b29295204ed50a5d5d1f0006c87030906049173e3f3f51005ac810b2116028326331462302b56552b2b56021661f0f5f5a00c667b17172e008767f13132600e2e7d212116000368703030600a567d15152a04ed5025d5d1f00084850116090001e870303020000c870103020000687010102041d62535356a02d0c451f5d3e03cf633333366046e60737376e0041a810a0f2301db50a0d7541001e6850909120080a7b0e1531046e60337376e023a65f27274e02a4e65393926000e786070709038463d31316201db5060d75410396c1f236946032cd3a55551100ddd7a27270d016866f1f1f3e02f764d2d2d5a03057562d374b01116751b1b36014ac6d153f2a01bba571a275b0012c85050f0a00023860105070003f86030703020166325254a027665929295202f6a0922337700546810f0f1e001268507070e000158603030102f6a0722337701cb667232346001777e05052d041d62135356a028326131462302f6a03223377024ea3f1e2d6900ea67719193200df27b232312027b429164d63002d6830b0b160396c1b236946009e73e0d0d75006c67f11112200156830313120024c8307150e000968505050a0040582151507005ac7f0b211600c667917172e021de6b333322003b65d050a5f008767d131326004a47f09162100a567b15152a01167761b212d01770671e4b190002a85020307000368503030600d8c751133220008483011609005be8115150e0001e850303020000c8501030200006850101020013b82071b0302d0c411f5d3e024ea3d1e2d69000e182031b05003f6810d0d1a001e683090912021b12a192d7303cf62d333366020166125254a00f992a0b2179018cc6517452e01116731b1b360396c15236946041d61b35356a0375f322d692d03dfe4d45452e019866921214201cb66523234600aaa5d05463f000d283050512013ef6e1b3f1b021660d0f5f5a0012c83050f0a0023782091509007ec7b0d271a0081f7e15151b005467f0f0f1e0493e3d4b4b3200273820b1309001268307070e02b655645451700ea675191932038463731316202d0c3f1f5d3e006a57e1b1b09) (by decide +kernel)

theorem block2304 : ∀ j : ℕ, 2304 ≤ j → j < 2304+128 → Good (8*j+7) :=
  rows_sound (a := 0x1686751f1f3e038464731316202f6a272233770375f422d692d006c685111122017b576333311001ce61010e63014ac73153f2a0402c0f256f4a005ac850b2116000368b0303060471f02337733003cc87091b12013ef761b3f1b0276c571d573a0000c8b010302000068b010102002ee890f0f0a03f751e5f5f1300c667f17172e00b138215231b00a568115152a00a8c7f0f2d1e03345564b4b19000a889021507001e6890909120402c09256f4a003f6870d0d1a01cb66d23234600c0f6a073f3f010ec77133926013b6771d1d3a009ed8221210b0402c05256f4a033c64d2f2f5e00d8c7b1133220384645313162012757a2d2d0f0002d8a01090502f6a232233770012986030921021de713333220012c89050f0a027665f292952006397a1b3b030002d8a05050103cf63b33336602d0c4b1f5d3e00b1372092d3f001268907070e000f089060f050028b86091f0700546850f0f1e0628e1757573a01db56641410d01116791b1b36007ec810d271a0276c551d573a01686731f1f3e01db51e0d7541001778205052d0330c3d21634201d9d6e393913002d6870b0b16014ac71153f2a04ed51a5d5d1f023a66327274e000968905050a0024c8707150e0005489020709006c683111122004058615150700ea67b1919320278d564b4b0f03dfe5545452e019866f212142013ce7b27271a015ea772121320396c292369460003689030306027b433164d63008768113132600c667d17172e0001e890303020000c890103020000689010102005be8515150e01bba5b1a275b03bcd4651511b010ec75133926013b6751d1d3a0330c3b2163420299756275b27001e687090912003f6850d0d1a0006386031b0100d8c79113322046e61737376e0396c2723694602b56572b2b56011d37a1b272702f6a1b22337701a5e752d2d1e03846413131620628e0b57573a027b431164d6303f750e5f5f1303345524b4b19046e61537376e033c6492f2f5e0012c87050f0a01db5160d7541002378609150901d4c63194b3202f6a1922337701116771b1b3603dfe5345452e001268707070e00546830f0f1e0628e0157573a007ec7f0d271a0222c5b1b5136044fd3257571d0013b860515070074617070e8504ed50e5d5d1f03f75065f5f13046e61137376e) (by decide +kernel)

theorem block2432 : ∀ j : ℕ, 2432 ≤ j → j < 2432+128 → Good (8*j+7) :=
  rows_sound (a := 0x33c6552f2f5e0001e8f0303020000c8f010302000068f01010200717660b0b630017a8d06091502f765b2d2d5a0276c5d1d573a002d88d0d0e0d01686791f1f3e0396c392369460087687131326044bb56454b33017b57a333311001e68d090912046e62f37376e00e2e8521211602d0c531f5d3e003f68b0d0d1a0003f8e010909004658a19190500a8c830f2d1e015ea7d212132000218e01030b027666529295201bba631a275b013da7116214d02a4e6f3939260402c21256f4a0000f8e010109000238e0105070012c8d050f0a01986752121420002d8e05050101dc76e214d2101d4c6b194b32024ea4f1e2d69010ec7b133926001268d07070e000f08d060f05029975e275b27023a66927274e033c6532f2f5e0017a8b06071b0402c1f256f4a00546890f0f1e00ddd8227270d041d63935356a020166d25254a00c0f6e073f3f0010e8d09090602f76592d2d5a008164d03731e007ec850d271a002d68b0b0b160471f1a337733000968d05050a04c261739397202d0c511f5d3e0006c8d030906011167d1b1b360493e4f4b4b32025bc6d2e4523004058a151507009cc7b13420b006c687111122006277e052d2d0002a8d020307000368d03030601686771f1f3e005ac870b21160471851414641003cc89091b120000c8d010302000068d01010200ea67f191932002ee8b0f0f0a014ac75153f2a0087685131326005be8915150e001a782011b2f03cf641333366044fd3e57571d00c668117172e001e68b090912013565d375a0500a8c810f2d1e003f6890d0d1a01d4c69194b3202f6a2b22337701986732121420396c3323694602b565d2b2b56023a66727274e018cc6f17452e02f76572d2d5a00b9a7d2d2d0604ed5265d5d1f010ec79133926013b6791d1d3a0493e4d4b4b3201cb66f232346020166b25254a02b6562454517002378a091509032cd4655551100627860f230f000a18a071701001268b07070e0402c15256f4a02f6a2922337701a5e792d2d1e021de7333332200546870f0f1e03f75225f5f1303dfe5945452e0396c3123694604c26073939720013e81020935007ec830d271a046e62537376e030575e2d374b011167b1b1b36002d6890b0b16002e2850929060108b660b374d000968b05050a0628e1f57573a) (by decide +kernel)

theorem block2560 : ∀ j : ℕ, 2560 ≤ j → j < 2560+128 → Good (8*j+7) :=
  rows_sound (a := 0x709e135d5d3e06342154d6e37008768b13132603345624b4b19003b66f050a5f003f68f0d0d1a044fd4a57571d023a66f27274e00ea68519193200e2e89212116009e7560d0d7500a568915152a013ce8527271a00c668717172e016867d1f1f3e0003f920307030012c91050f0a017b57e333311034bc03328719028323723237e041d64335356a000159203030105196153b3b76001269107070e0628e3557573a014ac7b153f2a02b56652b2b5602b656a454517007176a0b0b6304718594146410709e0b5d5d3e027b447164d6305196133b3b7600c0f86153115005468d0f0f1e0010e91090906003b18603232d00d8c83113322000d291070a050402c2d256f4a010ec7f133926000969105050a00ddd8627270d0375f4e2d692d0006c910309060709e015d5d3e0024c8f07150e0471f2a3377330396c3f23694602766692929520097e8b1b1b12018cc7517452e0002a91020307000369103030601d4c6f194b3206342034d6e37006c68b1111220001e9103030201cb675232346000069101010202d0c571f5d3e01116811b1b36023a66d27274e002ee8f0f0f0a0148281233219020167125254a0493e554b4b320384651313162046e63537376e0135663375a0502f6a37223377001e68f0909120299762275b270036b8a05192300ea6831919320628e3157573a003f68d0d0d1a05196013b3b76044fd4657571d00a568715152a00c668517172e0610b123f5b5b0402c29256f4a00a8c850f2d1e021663b0f5f5a033c6572f2f5e014ac79153f2a0471f2633773302f765d2d2d5a059550a63632101d9d763939130171b5a0d415b002378e09150904ed5325d5d1f046e63337376e001268f07070e000f08f060f05059550663632104c2623393972033455e4b4b19027b443164d63019867721214200d8c81113322010ec7d133926005468b0f0f1e03dfe5f45452e01a9463123f51038464f3131620020d8e0f0f05018cc7317452e001958e0f0f03000488d011b02002d68d0b0b16000968f05050a007ec870d271a04c262139397201cb6732323460024c8d07150e0135661375a05046e63137376e001ce8501212a020166f25254a0556e43515136021de773333220002a8f020307000368f030306000847f010342002148d070e13) (by decide +kernel)

theorem block2688 : ∀ j : ℕ, 2688 ≤ j → j < 2688+128 → Good (8*j+7) :=
  rows_sound (a := 0xa568d15152a00ea6891919320709e255d5d3e03b3a0b263985001269507070e013ce8927271a01cb67b23234600a8c8b0f2d1e009ed8e21210b059552a636321057360b3d3d7a01d4c75194b3203b3a0726398506342254d6e370402c39256f4a01686811f1f3e0010e95090906017b5823333110276c671d573a00546910f0f1e0709e235d5d3e0080a8b0e1531000969505050a0004893011b02002d6930b0b160384659313162003398a050f3700b9a872d2d0604c26353939720024c9307150e0007e8d013102033c65f2f2f5e00d8c871133220002a950203070003695030306007ec8d0d271a001778e05052d01275862d2d0f0001e950303020000c950103020000695010102024ea2b1e23870396c47236946006c68f111122015c9060d278f03cf651333366019867d21214202b656e454517005ac8f0b21160330c53216342009e75a0d0d7502b56692b2b5605196233b3b7602d0c5d1f5d3e001e6930909120222c6d1b513605ebf223f4d690108b720b374d01116851b1b36000c6930b1201008768d131326003f6910d0d1a0493e5b4b4b320474c1b27754e007628f151e0f002ca8b0633070041a8f0a0f2301cb67923234600e2e8b21211600ea68719193200a568b15152a0012c93050f0a02f76632d2d5a00c668917172e00f994e0b217901bba6b1a275b00a8c890f2d1e0396c45236946001269307070e016867f1f1f3e02f6a3f2233770278d664b4b0f046e63d37376e0471f3233773306d2f0e4d4d6303cf64f33336603dfe6545452e0013b920515070474c1727754e000bd920307150330c51216342005468f0f0f1e0020d920f0f05015455e0b633700195920f0f030402c33256f4a000969305050a002d6910b0b1601d9d7a3939130006c93030906051961d3b3b76004658a052d190024c9107150e02b56672b2b56010ec81133926013b6811d1d3a02783021155770493e594b4b3200036930303060222c6b1b5136004838a09310b0396c4323694603846553131620000c930103020000693010102004bf7a09095105ebf1a3f4d69059551e636321003cc8f091b12005ac8d0b2116018cc7717452e02f76612d2d5a0203a654b4b0a0089d8a23230701116831b1b36005be8f15150e04c262d393972001e691090912) (by decide +kernel)

theorem block2816 : ∀ j : ℕ, 2816 ≤ j → j < 2816+128 → Good (8*j+7) :=
  rows_sound (a := 0x546950f0f1e04ecc03297b520006c99030906002d6970b0b16021de83333322014827719195a0474c2f27754e001569703131205196333b3b7601cb67f2323460647d0e696923000369903030601686851f1f3e017b586333311027832a115577038465f3131620000c990103020000699010102002f49506151b002b5960b1b07007ec910d271a013ef861b3f1b00ddd8e27270d00d8c8b1133220017a97060915002ee970f0f0a006c693111122003cc95091b12004a489090b420474c2d27754e0276673292952005ac930b2116015c9220d278f001e697090912010ec87133926013b6871d1d3a0242d7a3f3f1502d0c631f5d3e00d4a87121b3f0006396031b01008348d0a232d0276c6b1d573a003f6950d0d1a0471f3e3377330089d86073f230087691131326003f08f1231030198681212142057361d3d3d7a04ed5465d5d1f0012c97050f0a01116891b1b360402c3f256f4a013da7d16214d0278326115577033456a4b4b190023796091509001269707070e03dfe6b45452e0396c4d23694600ea68b19193200273960b130900c668d17172e02b6572454517013ce8b27271a00a8c8d0f2d1e008708f122d0f0013b9605150703b3a192639850010e970909060628e4357573a01db5460d754101cb67d232346000d28f03033200546930f0f1e000969705050a025e6214d7e070005497020709002d6950b0b160080a8d0e1531046e64537376e063422b4d6e3700156950313120024c9507150e01275660f2369037740f1a5b7502d0c611f5d3e000369703030600a328d1d2d0a032cd5a55551103cf6553333660001e97030302023a67527274e00006970101020276c691d573a0022b92052509041d64d35356a0396c4b23694605736153d3d7a006c691111122002ee950f0f0a04c2639393972013b6851d1d3a0628e4157573a005ac910b21160278d6a4b4b0f044fd5257571d010147f0e313f001e69509091202f6a45223377000bd96090903019867f21214203774031a5b750402c3b256f4a046e64337376e013da7b16214d003f6930d0d1a008768f13132603b3a0f26398501116871b1b36004659219190502a4e793939260041a910a0f2305196293b3b76029976a275b27057360f3d3d7a02b566b2b2b56018cc7b17452e) (by decide +kernel)

theorem block2944 : ∀ j : ℕ, 2944 ≤ j → j < 2944+128 → Good (8*j+7) :=
  rows_sound (a := 0x2ee9b0f0f0a007ec950d271a024ea671e2d690242d0a15319305d061b3f3f7e006c69711112200ddd9227270d000a89b021507001e69b0909120013b9a071b03005ac970b2116005be9915150e02d0c691f5d3e02f766f2d2d5a000879a03031b025e6334d7e0702fbe5b51610e05d06193f3f7e0647d22696923003f6990d0d1a004a48b03421b03dfe7145452e014ac87153f2a046e64f37376e058d70e3985390012c9b050f0a00876951313260493e674b4b32057362d3d3d7a020167f25254a007629109321b03774291a5b75001269b07070e010ef1211119906342394d6e3700e3d8e2d2d09058d70a398539033c6692f2f5e0330c5f21634204ecc1b297b5200a569315152a0276677292952006278e052d2d03b3a2b263985019868521214202df0652a6923038466331316200c669117172e0020d9a0f0f0507f9e0f636342000969b05050a013ce8f27271a04ecc19297b5200546970f0f1e013da8116214d002d6990b0b160628e4b57573a0203a714b4b0a0278d060f874b05d06113f3f7e0024c9907150e0002a9b020307000369b03030602a4e7f39392602d0c671f5d3e059553a636321018cc8117452e05d060f3f3f7e000069b010102010ef0611119903774251a5b7505736293d3d7a035522b69690a01686871f1f3e04c2643393972007ec930d271a07f9e03636342002ee990f0f0a0647d1a696923002d8990d0e0d006c69511112200d8c8d1133220135671375a0505196373b3b7603b3a27263985001e69909091203cf65b33336601d4c7b194b3203774231a5b7502b56712b2b56000c6990b120105736273d3d7a020167d25254a0628e4957573a05d06033f3f7e003f6970d0d1a002f7860145210000f9a01010900d4a89121b3f0003f9a0307030087693131326023a67927274e0012c99050f0a0041a950a0f23041d65335356a000159a03030101014830e313f04c26413939720396c51236946001269907070e011168b1b1b3600e2e91212116001299603092100a569115152a0389a733f3f320276c6d1d573a04d852269691501ec37a1b4b3100ea68d19193200c668f17172e04ecc09297b52059553663632102f766b2d2d5a021664f0f5f5a04ecc07297b520278d6e4b4b0f02a4e7d393926000969905050a) (by decide +kernel)

theorem block3072 : ∀ j : ℕ, 3072 ≤ j → j < 3072+128 → Good (8*j+7) :=
  rows_sound (a := 0xce46b056e2d01275922d2d0f044fd6257571d001269f07070e002379e09150904ecc2d297b5200834950a232d042726b3f5a2d002229d151502002739e0b1309063060d4141820203a774b4b0a041d65d35356a013b68f1d1d3a02f6a572233770010e9f090906063060b4141820276c751d573a00f99620b217900a569715152a0020d9e0f0f05000969f05050a04c264d393972000549f02070903cf66333336601116911b1b3601d4c81194b3204ecc2b297b52002d69d0b0b160709e415d5d3e00ea69319193205736373d3d7a0002a9f020307000369f030306013ce9327271a034bc3f3287190135677375a0501986892121420000c9f010302000069f0101020242d823f3f1503f2a3769690e0474c3f27754e023a67f27274e0299776275b270080a950e15310278d220f874b007cb9a151519027667b2929520017a9d060915002ee9d0f0f0a0097e991b1b1205d06253f3f7e0046596052d19007ec970d271a003cc9b091b1201ec34a23870f006c699111122001e69d090912021de8933332204c264b39397205196413b3b76005ac990b2116018cc8517452e016868b1f1f3e006ae912d2d0200d8c911133220556e5f51513604ecc27297b520330c63216342003f69b0d0d1a0003f9e030703063423f4d6e37038466731316201dc782214d210012c9d050f0a004659a191905000159e030301024ea691e2d6900876971313260041a990a0f230108b7e0b374d001269d07070e010ec8d133926013b68d1d1d3a02f76712d2d5a007085105870a05d06213f3f7e001299a030921010ef1e11119901d4c7f194b3203345724b4b1900e2e95212116020168125254a00a569515152a0471f4a33773301a5e8d2d2d1e011168f1b1b3601d9d8639391302f6a53223377000969d05050a0402c4b256f4a00c669317172e00ea69119193205ebf3e3f4d6900546990f0f1e002d69b0b0b16013ce9127271a02028170e933102766792929520396c57236946046e65137376e000369d030306001928d0112430556e5d5151360375f622d692d0001e9d0303020000c9d010302000069d010102004059a15150701bba771a275b03cf65f33336604ecc21297b52002f49906151b038466531316200c0f9215311503b3a2f2639850097e971b1b12) (by decide +kernel)

theorem block3200 : ∀ j : ℕ, 3200 ≤ j → j < 3200+128 → Good (8*j+7) :=
  rows_sound (a := 0x36a3030306056ac1b2b81560024ca107150e0171b760d415b0001ea303030200c669917172e00006a301010202f6a5d22337700a8c990f2d1e00ea697191932000d29b030332003a29d051e1f08b58135b625b013ce9727271a051964b3b3b76006a59e1b1b090704d166f6f25010ef32111199033c6732f2f5e002eea10f0f0a0230a85414112002d8a10d0e0d0080a990e1531020168725254a046e65b37376e0628e5957573a019868d212142001e6a109091205ebf4a3f4d69007ec9b0d271a006c69d11112200021a201030b037743d1a5b7504ed55a5d5d1f03b3a3f263985005ac9d0b21160222c7f1b5136056ac152b815600023a201050702f76772d2d5a058d72e398539003f69f0d0d1a023a68327274e03dfe7945452e0012ca1050f0a041d66135356a00f99660b217900d8c95113322021de8d333322020282d0e933102b567b2b2b5600126a107070e0704d0e6f6f250041a9d0a0f23008769b1313260709e475d5d3e018cc8917452e059554a636321032fa2f1e912d00834970a232d001299e03092104ecc33297b52009e76e0d0d7501cb689232346056ac0f2b815601bba7d1a275b000d2a1070a050471f52337733063061b41418200096a105050a01dc786214d2100a569915152a057363d3d3d7a01068750a69230278342115577033c6712f2f5e009ed9a21210b002d69f0b0b16005469d0f0f1e014828119195a01116931b1b3600036a10303060024c9f07150e014829323321900ea6951919320001ea10303020000ca101030200006a1010102013ce9527271a01d4c83194b32020168525254a056ac032b8156056ac012b8156041d65f35356a01ec37219692303b3a3b263985019868b212142000849f01160902f76752d2d5a0222c7d1b513605ebf463f4d6906342454d6e3703cf6653333660396c5d2369460630615414182003cc9d091b12007ec990d271a001e69f090912006c69b111122010ef2a11119904ecc2f297b5202b56792b2b560402c51256f4a046e65737376e027667d292952000639e031b0100b9a932d2d060283283314623021de8b3333220171b720d415b003f69d0d0d1a00d8c93113322016868d1f1f3e06306114141820012c9f050f0a027b461164d6300d89760f156901bba7b1a275b) (by decide +kernel)

theorem block3328 : ∀ j : ℕ, 3328 ≤ j → j < 3328+128 → Good (8*j+7) :=
  rows_sound (a := 0x7ec9f0d271a01bba831a275b03846733131620003fa6030703005aca10b21160002da6050501017708f1e4b1901014910e313f003f6a30d0d1a0012ca5050f0a0330c6f2163420198691212142058d73a39853900181a2050723020168b25254a0628e5f57573a00126a507070e0485a0d2a3f9304ecc3f297b5201a9481123f5103cf66d33336608f8e176969460041aa10a0f23041d66735356a00d8c99113322008769f1313260493e754b4b32032fa3b1e912d0242d8a3f3f15033c6772f2f5e056ac272b81560276c7d1d573a033ae853f3f2a021de9133332200096a505050a05736473d3d7a00054a5020709023a68727274e0485a012a3f930028ba2091f0702f6a6122337704272733f5a2d00e2e9d21211605cfd12737317002d6a30b0b16018cc8d17452e00036a503030600546a10f0f1e009ed9e21210b0024ca307150e013b6951d1d3a0000ca501030200006a501010202b567f2b2b56044fd6a57571d07f9e3963634200c669b17172e035524769690a025e6494d7e0701116971b1b360704d226f6f2500ea69919193201a5e952d2d1e02d0c751f5d3e03774431a5b75051964f3b3b760647d3e696923056ac232b8156069360d43438604ed55e5d5d1f05736453d3d7a05cfd0a7373170709e4d5d5d3e04c2657393972001e6a30909120013b9e03072d001779e05052d063062941418201d9d8e393913006c69f11112205ebf4e3f4d69005bea115150e00087a203031b019868f212142005ac9f0b2116006516a014d6306936054343860396c63236946033c6752f2f5e003f6a10d0d1a00ddd9a27270d0012ca3050f0a0704d1e6f6f250276c7b1d573a025e6474d7e07004bf8e09095100159a2050917063062741418200126a307070e000f0a3060f0500d8c9711332205d06373f3f7e0041a9f0a0f23013da8b16214d008769d131326017b592333311046e65d37376e01686911f1f3e04ecc39297b5201275962d2d0f0010ea3090906033457a4b4b190283287314623013ef921b3f1b0402c57256f4a027668129295200096a305050a02a4e8939392600195a20f0f030006ca30309060704d1a6f6f2502d0c731f5d3e00a569b15152a010ec93133926013b6931d1d3a002d6a10b0b160647d3a696923005469f0f0f1e) (by decide +kernel)

theorem block3456 : ∀ j : ℕ, 3456 ≤ j → j < 3456+128 → Good (8*j+7) :=
  rows_sound (a := 0x15459637370b020168f25254a02df0792a692306f960945458a05eec112d875a01d4c8d194b320002aa902030700036a9030306002caa1063307063063941418206f960545458a02d0c7b1f5d3e00546a50f0f1e00006a9010102021de953333220171b7e0d415b009eda221210b027b46f164d63013da9116214d04c265f3939720704d326f6f25004a49903421b00870a1122d0f056ac332b8156010687f0a69230330c73216342010ec9913392600c669f17172e023a68b27274e002eea70f0f0a00a8c9f0f2d1e05cfd267373170276c811d573a028328d31462300ea69d19193202a4e8f393926033c67b2f2f5e001e6a7090912013ce9d27271a003cca5091b12046e66537376e010ef42111199000c6a70b12010013ba203072d08f8e256969460276687292952006c6a311112204ecc45297b52007eca10d271a02f767f2d2d5a01dc78e214d21005aca30b211602b56832b2b5600c0f9e153115003f6a50d0d1a0013ba6030f150299782275b270199899272a2704bf04736872d0471f5e3377330402c5f256f4a00126a707070e0396c6923694601bba851a275b063063541418200c0f8e073f3f019869321214205cfd227373170704d2e6f6f250041aa30a0f2305196553b3b76003339e031b31020168d25254a00876a1131326044fd6e57571d00d8c9b113322000d2a7070a05000bda60307150018f9a01133f00096a705050a0020da60f0f0506936214343860006ca703090602b658645451700717860b0b63012759a2d2d0f001efa6090b0f0315b1e135f8501686951f1f3e019440f079a3f002d6a50b0b1600036a7030306006399a1b3b0300a569f15152a00546a30f0f1e0024ca507150e0000ca701030200006a7010102003de971b4201041d66935356a0485a172a3f9304ed5625d5d1f010ec97133926013b6971d1d3a00ce475056e2d010ef3e11119900c669d17172e0402c5d256f4a003a2a1051e1f01cb68f23234608f8e1d69694601116991b1b3600ea69b19193203dfe7f45452e0396c672369460630631414182013ce9b27271a02b56812b2b56000bda609090302f6a63223377001e6a5090912003cca3091b12014c1921745210080a9d0e153107f9e3d636342000c6a50b1201069361b434386006c6a1111122) (by decide +kernel)

theorem block3584 : ∀ j : ℕ, 3584 ≤ j → j < 3584+128 → Good (8*j+7) :=
  rows_sound (a := 0x13b69d1d1d3a000c6ab0b1201070cb0237697d00ea6a1191932058d74a398539011169f1b1b3603f756a5f5f13005bea915150e00177a605052d006c6a7111122000d2ab050512018cc9517452e046e66b37376e0012cab050f0a005aca70b2116003f6a90d0d1a002f79a0145210069c77015e5101cb695232346004a4a709162100126ab07070e06f961f45458a00339a2050f3701d01060f2da500237aa09150904ed56a5d5d1f08aa2095b824105cfd327373170396c6f2369460276c851d573a00ddda227270d00222a915150205d064b3f3f7e0278d864b4b0f0709e5b5d5d3e000d2ab070a05027668b292952000bdaa03071500096ab05050a033c67f2f2f5e0020daa0f0f050006cab03090601d9d9639391308f8e3169694600df2a3232312019869721214200d8c9f11332202b56872b2b5602f76832d2d5a0002aab02030700036ab030306002d6a90b0b160299786275b2703b3a532639850001eab0303020000cab01030200006ab01010200546a70f0f1e00e2ea321211607cc51275752700a56a315152a017b59a33331101d4c8f194b3206f961945458a001a7a2011b2f01686991f1f3e051965b3b3b7604ecc4b297b520037b9609510305d06493f3f7e056ac392b815600084a90116090017aa9060915002eea90f0f0a0194425079a3f00c66a117172e058d746398539010ec9b133926013b69b1d1d3a0709e595d5d3e06d2f564d4d63001e6a9090912006279e052d2d00ea69f191932011169d1b1b36018cc9317452e023a68d27274e07cc50a75752702997260d75750000faa010109014ac97153f2a0402c63256f4a006c6a51111220002daa05050102f6a69223377007eca30d271a06f961345458a005aca50b21160012ca9050f0a003f6a70d0d1a00555a20d310905736513d3d7a033c67d2f2f5e021b172192d730474c5727754e00126a907070e00f99720b21790315b2a135f8503cf673333366015457e0b633703f75665f5f1305196593b3b7603dfe8345452e02f76812d2d5a02b56852b2b5603345824b4b1901014950e313f046e66737376e0647d4a6969230089da223230700876a313132600111a201310907f9e4563634200096a905050a0628e6557573a00d8c9d11332206f960b45458a015f9620f8719) (by decide +kernel)

theorem block3712 : ∀ j : ℕ, 3712 ≤ j → j < 3712+128 → Good (8*j+7) :=
  rows_sound (a := 0x168fa223232d010ef5211119905d06533f3f7e001fbae090d0d05196633b3b7600036af0303060647d5669692307cc52a757527002d6ad0b0b16056ac452b81560000caf01030200006af01010200156ad0313120024cad07150e057365b3d3d7a0471f6a33773300546ab0f0f1e04272112d2da201d9d9a39391303774591a5b75019869b21214200e2ea7212116041d67535356a00a56a715152a05ebf623f4d6904c266939397203f756e5f5f13025e65d4d7e0708aa2215b82410017aad060915002eead0f0f0a046e66f37376e02997360d7575017b59e333311000bdae090903006a5aa1b1b0908f8e3b69694604ecc53297b52001e6ad09091203dfe8945452e00c66a517172e0630647414182021de9b33332202f76872d2d5a076260b47478e01d4c93194b3200023ae01050707cc526757527010ec9f133926013b69f1d1d3a00ea6a3191932002dfa207073f00d4a9f121b3f006c6a9111122013cea327271a0012cad050f0a076260547478e0080aa50e1531003f6ab0d0d1a03cf6793333660a06e0b6f6f4a01a5e9f2d2d1e00126ad07070e02b658e454517018cc9717452e014ac9b153f2a0402c69256f4a069363943438600465aa1919050709e5f5d5d3e015270e1313ab01cb69723234602a4e95393926006519a07154d0010ead0909060a06e016f6f4a063064541418204c266739397202d0c811f5d3e06f962745458a00096ad05050a010ef4e111199015270a1313ab00876a713132602997320d757501068850a6923038467d31316200891a2092b2b011d3a21b272700c06130912ab0276c871d573a0002aad02030700036ad03030608f8e37696946002d6ab0b0b1606936374343860001ead030302019869921214200006ad0101020024cab07150e0396c7123694600546a90f0f1e044fd7657571d033c6812f2f5e0330c792163420493e7f4b4b3200a56a515152a02b56892b2b56056ac3f2b815601545820b633702f76852d2d5a00405aa151507020169325254a007466d070e8500084ab01160907cc51e757527016869b1f1f3e0135f9e1b391d01d4c91194b3203cf67733336608f8e3569694600bf4a111361900c66a317172e000a8ab021507001e6ab09091200a8ca30f2d1e009ab6a0f8705010ec9d133926) (by decide +kernel)

theorem block3840 : ∀ j : ℕ, 3840 ≤ j → j < 3840+128 → Good (8*j+7) :=
  rows_sound (a := 0x15c9620d278f00c66a917172e0628e7357573a0171b8a0d415b00a8ca90f2d1e00015b2030301027669329295201686a11f1f3e0012cb1050f0a013efa21b3f1b006c6ad1111220276c8d1d573a0007eab013102003f6af0d0d1a00627a6052d2d00126b107070e013b6a31d1d3a007ecab0d271a01116a51b1b36063064f414182058d7563985390108b960b374d0384683313162035526169690a01d4c97194b3202b568f2b2b5600381a21745010010eb109090601a5ea32d2d1e056ac4b2b815601bba911a275b041d67935356a0402c6f256f4a00096b105050a02f768b2d2d5a0471f6e3377330006cb103090604bf05b36872d0493e854b4b32018cc9b17452e0693643434386004ecab071e2300876ab13132607cc5327575270002ab102030700036b103030601cb69b2323460678c152f8d5e00717920b0b63002d6af0b0b160000cb101030200006b1010102023a69527274e03c4b4e2393310024caf07150e01a948f123f51037745d1a5b750678c132f8d5e00546ad0f0f1e00d8ca511332206d2f624d4d6304ed5725d5d1f032cd1211995500195ae031b0f03cf67d33336600e2ea9212116056ac492b815600a56a915152a009edaa21210b00084af011609019869d212142002eeaf0f0f0a06f963345458a06936414343860678c0f2f8d5e02d0c851f5d3e015459e37370b003a2ab051e1f01db59641410d001e6af09091204ecc57297b520276c8b1d573a05196653b3b760a06e1f6f6f4a000c6af0b120100c66a717172e003dea705360f016869f1f1f3e05d06553f3f7e03b3a5d2639850097eab1b1b12020169725254a0678c092f8d5e000d2af05051206c87263f933f0194439079a3f006c6ab111122013b6a11d1d3a03dfe8b45452e01d4c95194b32003f6ad0d0d1a005acab0b2116007eca90d271a00126af07070e0704d466f6f25069363f43438603f2a5d69690e0020aad061d090242d963f3f15076261947478e044fd7a57571d027b479164d6307f9e536363420396c7523694600339a6050f37014ac9d153f2a018cc9917452e00762ab151e0f01ec3760f4b690041aab0a0f23065d42131628500096af05050a00ddda627270d01cb6992323460006caf03090602a4e97393926023a69327274e00876a9131326) (by decide +kernel)

theorem block3968 : ∀ j : ℕ, 3968 ≤ j → j < 3968+128 → Good (8*j+7) :=
  rows_sound (a := 0x6b5010102014829919195a01ec37e0f4b69014aca3153f2a0704d526f6f250024cb307150e04c267339397201d016a0f378702b56932b2b56032cd86555511018cc9f17452e00546b10f0f1e0485a492a3f9303dfe9145452e08aa2395b8241076263147478e0299792275b2701cb69f2323460160ba621391b00405b215150700d8ca911332202f768f2d2d5a002eeb30f0f0a03b3a6526398500a56ad15152a015eaa7212132069364b43438602b659645451700717960b0b63023a69927274e001e6b30909120493e894b4b32007087705870a07ce6174949920014ab30f0f0201014a10e313f041d67d35356a0013bb2071b0305d065d3f3f7e01986a1212142056ac512b81560020db207190900087b203031b089e5167b7b2900c66ab17172e0222c951b5136009ab760f87050012cb3050f0a0485a472a3f930203a914b4b0a032cd26119955006c6af11112200177ae05052d003f6b10d0d1a00126b307070e0a06e2f6f6f4a005acaf0b211600ea6a919193200aaa9905463f007ecad0d271a0276695292952010eca5133926013b6a51d1d3a01116a71b1b3600084a701034203cf681333366020169b25254a010688d0a69230276c8f1d573a000d2b3070a0500a32ab1d2d0a07ce60f49499200096b305050a04ecc5d297b5201a5ea52d2d1e0006cb303090601d4c99194b320678c232f8d5e07ce60d494992089e50e7b7b2905736633d3d7a02b56912b2b5600dddaa27270d0002ab302030700036b303030603dfe8f45452e02f6a7722337705eec3d2d875a0001eb3030302002d6b10b0b1600006b3010102033458e4b4b1902f768d2d2d5a033c6892f2f5e0024cb107150e01db5760d754101cb69d23234608f8e47696946041d67b35356a00546af0f0f1e02a4e9b39392603c4b5223933100627ae0f230f089e5027b7b2900d8ca7113322023a69727274e01ec38a19692305196693b3b760474c6727754e00084b101160900a56ab15152a002eeb10f0f0a0334572237d2d000e7b2070709000bdb2090903010149f0e313f046e67537376e05eec3b2d875a01d9d9e393913001e6b109091203bcd8651511b0a06e296f6f4a0396c7923694604272853f5a2d000c6b10b1201076262747478e003ccaf091b120709e675d5d3e) (by decide +kernel)

theorem block4096 : ∀ j : ℕ, 4096 ≤ j → j < 4096+128 → Good (8*j+7) :=
  rows_sound (a := 0x396c8123694600126b707070e003f6b50d0d1a02b659a45451701986a5212142083d6014b4b960103ead213112005acb30b2116038468b31316201770a31e4b19043ad6a378723033c68f2f2f5e007ecb10d271a059557263632100ea6ad19193203774691a5b750708c0731936201686a71f1f3e013cead27271a00096b705050a063065b4141820708c0331936201116ab1b1b36013b6a91d1d3a0020db60f0f050041ab30a0f23021dea53333220017ab506071b004839201692300c0fae1531150002ab702030700036b703030600b13aa0f3f150678c332f8d5e00fb98a2373050001eb70303020000cb701030200006b7010102002d6b50b0b16021667f0f5f5a0330c872163420709e6f5d5d3e056ac572b81560024cb507150e013838e0f6f1b00249a2011951013daa116214d042728b3f5a2d0704d566f6f25014aca5153f2a00546b30f0f1e0276c931d573a015c96a0d278f07f9e6163634200627b20f230f05736693d3d7a07ce62549499202d0c8d1f5d3e06f964545458a06ddd267d7d19002eeb50f0f0a000e7b607070902b56952b2b5600d8cab113322046e67b37376e00a56af15152a002b5a201214d07cc542757527001e6b5090912056ca152e45a10002db601090505d06613f3f7e0014ab50f0f02051966f3b3b7607ce62349499203345924b4b1904c267539397202f76912d2d5a0987f365b5b75056ca132e45a1023a69b27274e00015b6030301033c68d2f2f5e08aa23d5b8241005beb315150e0012cb5050f0a00c66ad17172e089e5227b7b29056ca112e45a100a8cad0f2d1e0493e8b4b4b32006c6b111112200126b507070e017b5a6333311032cd2e11995500e3daa2d2d09005acb10b211601c0e6d0e39850222c971b51360926d3e69773f00ea6ab191932041d67f35356a00627aa052d2d0080aad0e15310010eb50909060678c2d2f8d5e010eca713392601116a91b1b36021dea3333322063065741418200096b505050a004adb2151b0703bcd8a51511b0276697292952044fd8257571d00483b20b1519020169d25254a0402c75256f4a076263347478e05d065f3f3f7e04ab5864b552d0002ab502030700036b5030306056ca032e45a10276c911d573a00876af1313260001eb50303020000cb5010302) (by decide +kernel)

theorem block4224 : ∀ j : ℕ, 4224 ≤ j → j < 4224+128 → Good (8*j+7) :=
  rows_sound (a := 0x2028670e933106f964f45458a00627b60f230f046e68137376e02016a325254a002eeb90f0f0a000bdba09090306306614141820168fae23232d06342754d6e37027669d292952013daa516214d000a8b9021507001e6b90909120708c21319362002f4b706151b00a56b315152a0000fba01010900d8caf113322006a5b61b1b0906d2f724d4d63057366f3d3d7a049d4431e6987018cca517452e04c267b39397200015ba0303010a06e436f6f4a000d2b9050512083d61d4b4b9600129b6011b1b01cb6a52323460330c8b21634204ecc69297b5201275ae2d2d0f041d68535356a056ac5d2b8156037746d1a5b7500126b907070e0647d6a696923003f6b70d0d1a006c6b511112200651ae0b3f0b083d61b4b4b96076264147478e02df08f2a6923005acb50b211606c87463f933f089e5327b7b29003b69f050a5f01986a721214201d9da6393913023a69f27274e00465b6191905017b5aa33331102d1e954d4d1200096b905050a0709e735d5d3e00465b2052d1902f76952d2d5a0708c1b319362004a4ab03421b01686a91f1f3e056ca272e45a10396c8323694601116ad1b1b36010ecab133926013b6ab1d1d3a00036b903030602997520d75750556e8751513601ae5aa2d331b0001eb90303020000cb901030200006b901010200048b7011b02002d6b70b0b1600876b31313260493e8f4b4b3206f964b45458a07ce62f4949920024cb707150e056ac5b2b815606936554343860203a974b4b0a04ecc67297b5202016a125254a0628e7d57573a0375f8a2d692d00546b50f0f1e007c5b20d1b27037746b1a5b750a06e3f6f6f4a00b13b215231b013daa316214d014aca7153f2a0708c153193620017ab7060915083d6114b4b9601d4c9f194b32056ca232e45a1041d68335356a02028630e9331063065d41418200e2eb1212116009edb221210b001e6b7090912076263d47478e01db57e0d75410678c372f8d5e0a06b02517575044fd8657571d003a2b3051e1f01cb6a32323460709e715d5d3e02d0c8f1f5d3e02b56972b2b5601bba991a275b0020db6071909083d60b4b4b9602a4ea139392600026b701021301ed14a31a1070012cb7050f0a03cf6873333660693653434386004fba6034b190402c79256f4a00c66af17172e) (by decide +kernel)

theorem block4352 : ∀ j : ℕ, 4352 ≤ j → j < 4352+128 → Good (8*j+7) :=
  rows_sound (a := 0x46e68537376e02a4ea73939260708c2f31936200e3db22d2d090402c81256f4a08af60f4d4d9a00ea6b3191932089e53e7b7b2900036bd030306017b5ae33331101d9daa393913002dfb207073f02b569d2b2b560000cbd01030200006bd01010206ddd3e7d7d1901770a91e4b1901116b11b1b36002d6bb0b0b16056ac632b8156010ecaf133926013b6af1d1d3a03dfe9b45452e00876b713132600d4aaf121b3f0708c2d31936206c874e3f933f041d68935356a0704d626f6f2502f6a85223377083d62b4b4b96033459a4b4b19069365d43438600546b90f0f1e071701f42a53702f76992d2d5a05736733d3d7a0822f0a45a145027b48b164d6305196793b3b76002eebb0f0f0a007088305870a01a949d123f51002b5ba0b1b0703cf68d3333660822f0645a14503f2a7369690e0708c2b319362001e6bb0909120a06e496f6f4a02016a525254a0384691313162009edb621210b014acab153f2a00a56b515152a056ca332e45a1013daa716214d0a06b2651757500d8cb1113322027669f292952003ccb9091b120020dba07190900087ba03031b08aa24d5b8241097ad0e81812b0012cbb050f0a046e68337376e089e53a7b7b29018cca717452e076264747478e032cd42119955083d6274b4b9600126bb07070e000f0bb060f0500672b3091932003f6b90d0d1a097ad0a81812b006c6b711112200c66b317172e0013bb603072d056ca312e45a100a8cb30f2d1e005acb70b21160171b960d415b03bcd9251511b04ed5825d5d1f06306634141820628e8157573a0708c2731936206f965145458a00096bb05050a0013bba05150700054bb02070901986a921214200762af06312d00ea6b11919320020dba0f0f0502d0c931f5d3e00195ba0f0f03023a6a127274e0041ab70a0f230002abb02030700036bb03030602b659e45451701686ab1f1f3e01116af1b1b360001ebb0303020000cbb01030200006bb01010200c0fb215311500339b2050f37002d6b90b0b1602997560d7575000eeb701112200876b5131326021dea93333220024cb907150e032cd8e5555110678c3f2f8d5e00a56a131510201a5ead2d2d1e08f8e59696946033c6932f2f5e038468f3131620704d5e6f6f2500546b70f0f1e0709e755d5d3e056ca2d2e45a1) (by decide +kernel)

theorem block4480 : ∀ j : ℕ, 4480 ≤ j → j < 4480+128 → Good (8*j+7) :=
  rows_sound (a := 0x2d0c991f5d3e003ccbd091b1206f965b45458a033459e4b4b190012cbf050f0a0686a0787871202df0972a6923076265147478e02f769d2d2d5a035527969690a00156b703063900126bf07070e0709e7d5d5d3e04ecc73297b520097ebb1b1b12013daab16214d003f6bd0d0d1a0628e8757573a03183a22d41410b23e3975754e006c6bb11112200651ae07154d02f6a892233770010ebf09090600177ba05052d00c66b717172e02766a3292952018ccab17452e00a8cb70f2d1e00096bf05050a01dc7820b636300054bf02070903846953131620822f2245a14501cb6ab23234605d06713f3f7e0020dbe0f0f05059557e636321083d6354b4b960678c4b2f8d5e0002abf02030700036bf0303060080ab70e15310041abb0a0f2300ea6b51919320001ebf0303020000cbf01030200006bf010102013ceb527271a0396c8b23694601986ad212142071702b42a537002d6bd0b0b16079ec05339966013569f375a050276c9d1d573a01116b31b1b360024cbd07150e01bbaa11a275b00876b9131326010ecb1133926013b6b11d1d3a03f75865f5f1308f8e61696946023a6a527274e069366143438600dddb627270d0402c83256f4a00546bb0f0f1e012f30a15bd0708af61b4d4d9a02b65a2454517097ad2281812b01a5eb12d2d1e0330c912163420471f8233773302d0c971f5d3e03ea60b63a209022839a19395d06ddd427d7d1900e3da609512d0708c33319362001e6bd09091207ce6414949920628e8557573a0000fbe01010902f769b2d2d5a0003fbe0307030168fb223232d083d6314b4b96044fd8e57571d00a56b715152a0222ca11b513600015be03030100834b50a232d02016a725254a027b48d164d6300d8cb3113322049d44d1e69870012cbd050f0a0b23e3375754e033c6972f2f5e005bebb15150e01db5860d7541097ad1e81812b002e2b909290600126bd07070e02766a12929520203a9d4b4b0a0485a5d2a3f93003f6bb0d0d1a01d4ca5194b32018cca917452e006c6b91111220493e954b4b3207ce63f49499200c66b517172e0822f1645a145005acb90b211601cb6a923234600639b21b3b03000d2bd070a0500c064f0912ab0926d5269773f00096bd05050a08af6114d4d9a007ecb70d271a0006cbd030906) (by decide +kernel)

theorem block4608 : ∀ j : ℕ, 4608 ≤ j → j < 4608+128 → Good (8*j+7) :=
  rows_sound (a := 0x876bd131326041d69135356a02a4ead39392601116b71b1b3601545b237370b003deb51b42010708c4131936200546bf0f0f1e0628e8b57573a0384699313162013b6b51d1d3a002eec10f0f0a03d3b9a375f2d08af62f4d4d9a0493e9b4b4b32056ac6d2b815605eec612d875a01356b319421b009e79a0d0d75001e6c1090912041763d15857e04c268739397201a5eb52d2d1e01bbaa51a275b0276ca11d573a023a6a927274e01dc7860b6363063066f41418202b56a32b2b5600015c20303010556e93515136079ec23339966097ad3281812b000d2c105051200a56bb15152a02b65a645451707ce64b49499206f965f45458a0708c3f3193620375f962d692d092460b4f4f9e005bebf15150e027837e11557700126c107070e00d8cb711332205196813b3b7601db5aa41410d0c4fe177b7b5205d06753f3f7e003f6bf0d0d1a0678c512f8d5e02d0c9b1f5d3e046e68b37376e001b3ba011d2d006c6bd11112209246014f4f9e012759e0f236902f769f2d2d5a08af62b4d4d9a005acbd0b21160120c9509376e00096c105050a0402c87256f4a05cfd667373170006cc1030906012f32215bd07024ea991e2d6906ddd4a7d7d190a06e556f6f4a007ecbb0d271a08aa2595b82410471f8633773302766a529295200036c1030306044fd9257571d056ca432e45a101cb6ad2323460001ec10303020000cc101030200006c10101020704d6a6f6f2500ea6b7191932063066d41418204ecc75297b5203cf693333366002d6bf0b0b160647d76696923002dfb607073f04c2685393972017b5b23333110024cbf07150e01986af21214208f8e65696946079ec1b33996600876bb13132601db58a0d7541007088905870a013efb21b3f1b0c4fe0b7b7b5201686b11f1f3e013b6b31d1d3a01770ad1e4b1900546bd0f0f1e0556e915151360276c9f1d573a01bbaa31a275b05d06733f3f7e0396c8d23694603b3a79263985023a6a727274e0a06e536f6f4a083d6394b4b9601a5eb32d2d1e021deaf33332208aa2575b8241001e6bf09091200129be030b1b00ce497056e2d08af6254d4d9a0014abf0f0f02033aea53f3f2a046e68937376e056ac692b815600be5ba191d1d009edba21210b00e2eb921211603f93622d9b2300a56b915152a) (by decide +kernel)

theorem block4736 : ∀ j : ℕ, 4736 ≤ j → j < 4736+128 → Good (8*j+7) :=
  rows_sound (a := 0x465c2191905004a4c109162100c66bd17172e03f2a8169690e02997a6275b2700a8cbd0f2d1e00036c5030306004adc2151b07007ecbf0d271a02016af25254a0001ec503030208af6394d4d9a00006c50101020822f3a45a1450a61d1287872d083d6474b4b96029976a0d75750668a05324baf06f966545458a0396c93236946002d6c30b0b1601a94a7123f51018ccb117452e00e3dba2d2d0900ea6bb1919320024cc307150e00483be09310b000eec1011122013cebb27271a01cb6b123234609246234f4f9e04ecc7b297b520330c9921634200876bf131326009ab8e0f870503f750213ab5f079ec2f339966017b5b633331101014b30e313f00546c10f0f1e01482ab19195a0017ac306091501986b321214200405c215150706d2f824d4d6305eec652d875a010ecb7133926013b6b71d1d3a01686b51f1f3e000a8c3021507001e6c309091207cc5627575270678c572f8d5e0402c8b256f4a044fd9657571d000c6c30b1201041d69335356a057367f3d3d7a00612a10e6f03079ec2d339966038469b31316204ed58e5d5d1f027b495164d6303cf697333366009edbe21210b00026c3010213069366b4343860012cc3050f0a00a56bd15152a0822f3645a1450c4fe257b7b520276ca31d573a080252287871b005bec115150e00126c307070e0013bc2030f150709e835d5d3e00870bd122d0f092461d4f4f9e035527f69690a00d8cb9113322003f6c10d0d1a00234bd122f0101db58e0d7541083d6434b4b9603057a62d374b0010ec3090906006c6bf111122056ac6f2b8156000d2c3070a0501ec3920f4b6902541121133bb00096c305050a076265947478e0647d7a6969230006cc303090600c66bb17172e000bdc2030715013daaf16214d06306714141820020dc20f0f0502d0c9d1f5d3e0222ca71b5136007ecbd0d271a00036c303030602f76a12d2d5a015275a1313ab025410e1133bb05196833b3b760000cc301030200006c3010102089e54e7b7b29015c97e0d278f0080abb0e15310278d760f874b01d4cab194b32025e67f4d7e07002d6c10b0b16005cdba0b0f370693669434386057367d3d3d7a013ceb927271a0024cc107150e00c065b0912ab0203aa34b4b0a010ef76111199033c69d2f2f5e02541061133bb) (by decide +kernel)

theorem block4864 : ∀ j : ℕ, 4864 ≤ j → j < 4864+128 → Good (8*j+7) :=
  rows_sound (a := 0x9edc221210b00393be093d050a61d2687872d00e2ec121211601c0e890e398500126c707070e005bec515150e0013bc6030f15024eaa11e2d69010ef7e1111990708c4f31936209246314f4f9e0668a21324baf00834bf0a232d003f6c50d0d1a05ed421227799099c6155151a208af6414d4d9a0c4fe357b7b5203f752213ab5f006b3be07233100d8cbd113322006c6c311112200096c705050a0041aab01315a059558a636321099c6135151a2005acc30b21160668a1f324baf0693671434386044fd9a57571d038469f313162083d64d4b4b960493ea14b4b32014acb7153f2a00036c7030306029976e0d75750631f2a23917d03cf69b3333660001ec70303020000cc701030200006c701010201761ae13315106f966945458a07f9e7d636342056ac752b815601527621313ab049d4611e6987083ac0f359f6a02016b125254a002d6c50b0b1603dfea745452e0474c8727754e063067741418200156c50313120024cc507150e05736833d3d7a0668a1b324baf00ea6bd191932049179e3f3f5105ed41b227799099c6095151a205d067d3f3f7e03345a64b4b19004ecc1071e2300876c1131326083ac09359f6a01db5920d754101cb6b32323460c4fe317b7b5200546c30f0f1e099c6015151a2002eec50f0f0a0396c9523694601116bb1b1b36083ac03359f6a02766ab29295201482bb23321900dddbe27270d07cc566757527001e6c50909120822f3e45a145010ecb9133926013b6b91d1d3a0014ac50f0f0201686b71f1f3e00d4ab9121b3f0708c4b319362024ea9f1e2d69079ec35339966042095a233fa10678c5b2f8d5e07ce6554949920c4fe2f7b7b52000d2c5050512033c6a12f2f5e05ed4152277990012cc5050f0a0647d7e69692300e2ebf212116003a2c1051e1f00a56bf15152a021deb533332205196873b3b7600126c507070e000f0c5060f0507f9e7b636342083d6494b4b96058d77a398539009ccb913420b023a6ad27274e0402c8d256f4a003f6c30d0d1a0097ec11b1b1203b3a8126398503cf6993333660704d726f6f250276ca51d573a009e79e0d0d75006c6c1111122097ad3e81812b05736813d3d7a00096c505050a02b65aa45451705d067b3f3f7e0006cc503090600672bd0919320668a0d324baf) (by decide +kernel)

theorem block4992 : ∀ j : ℕ, 4992 ≤ j → j < 4992+128 → Good (8*j+7) :=
  rows_sound (a := 0x17ac906091500546c70f0f1e044fd9e57571d00021ca01030b092463b4f4f9e00c0fc215311503f75965f5f1308af6494d4d9a018ccb717452e001e6c9090912041d69b35356a0003fca030703027b49d164d6301116bf1b1b36083ac27359f6a01cb6b72323460222caf1b513600015ca03030100f999e0b2179002f4c706151b0d8ae0b81815601d4cb3194b3206c876a3f933f010ecbd133926013b6bd1d1d3a01986b92121420012cc9050f0a006a5c61b1b0901686bb1f1f3e0678c632f8d5e02f6a9722337702766af29295202a4eb539392600126c907070e00e2ec321211602d0ca51f5d3e00a56c315152a04272a33f5a2d0987f665b5b75007a3c6171911083d6534b4b96044168123537e0693675434386003f6c70d0d1a097ad4a81812b0010ec9090906099c6235151a2021deb9333322048531e1773a10485a732a3f930396c9923694600096c905050a006c6c511112200054c90207090006cc903090604c26913939720485a192a31bd005acc50b211604272652d2da200222c7151502033c6a52f2f5e09246374f4f9e0709e8b5d5d3e00036c903030606f966d45458a00e79b60d274b0668a29324baf00c66c117172e0000cc901030200006c901010200a8cc10f2d1e007ecc30d271a079ec3f33996601275be2d2d0f056ca572e45a10041ac50a0f23046e69537376e0822f4645a14502b56ab2b2b56002d6c70b0b160493ea34b4b32083d6514b4b9601db5b241410d00156c70313120024cc707150e0cb07026969870668a27324baf041d69935356a02016b325254a05ed4272277990a61d2a87872d00ea6bf19193202997aa275b2700a32c11d2d0a051968b3b3b76013cebf27271a00876c3131326035280d12bd3f04ecc81297b52018ccb517452e00546c50f0f1e002eec70f0f0a0013ec10209350222cad1b51360682e7b3f7f4602f6a9522337701cb6b5232346002b5c60b1b0701116bd1b1b36001e6c709091201d4cb1194b3203b3a8526398508af6434d4d9a083ac1b359f6a076266347478e02f76a72d2d5a097ad4681812b01986b7212142013b6bb1d1d3a0c4fe377b7b5204853121773a101686b91f1f3e01d9db639391305cfd72737317019d73a1515bd007089305870a0012cc7050f0a04c268f393972) (by decide +kernel)

theorem block5120 : ∀ j : ℕ, 5120 ≤ j → j < 5120+128 → Good (8*j+7) :=
  rows_sound (a := 0xc66c517172e04ed59a5d5d1f099c6335151a20a176195353a60678c692f8d5e02f6a9b223377002d6cb0b0b16083ac33359f6a000a5ca05210105196913b3b760d8ae238181560024ccb07150e023a6b527274e099cf024baf4b0675c0546bd230a176175353a6097ad5281812b0080ac50e15310a61d3a87872d071705542a537056ca5f2e45a1033c6a92f2f5e01bbab11a275b0396c9d23694606f967345458a00249ba01195100ea6c319193200876c713132604ecc87297b5200546c90f0f1e0474c8f27754e00405ca151507083ac31359f6a02b56af2b2b5600627c2052d2d02016b725254a001e6cb090912012f34a15bd0700b13ba155109083d6594b4b960014acb0f0f02000c6cb0b1201057368b3d3d7a0493ea74b4b3203846a531316201116c11b1b3600084c1010342002f4c906151b02997ae275b27017b5be333311009e7a60d0d7501cb6b923234603dfead45452e046e69937376e00087ca03031b089e5627b7b29003ccc9091b12013b6bf1d1d3a0d8ae1d81815601d4cb5194b3200126cb07070e027b49f164d6301686bd1f1f3e063067f41418200e2ec5212116007e9ba09510f00a56c515152a056ca5d2e45a1048532a1773a101a5ebf2d2d1e0194475079a3f003f6c90d0d1a03bcda651511b002fdca0f110902f76ab2d2d5a07ce66149499200834c30a232d0402c95256f4a00096cb05050a083ac2d359f6a0a176035353a6006c6c7111122021debb333322083d6574b4b96006b3c20723310628e9757573a005acc70b211602832b53146230020dca0f0f05076266947478e00036cb0303060926d6e69773f0037bba09510302df0a52a69230647d866969230000ccb01030200006cb0101020c4fe417b7b5200c66c317172e003b6b3050a5f0708c57319362007ecc50d271a023a6b327274e015eabf2121320041ac70a0f23033c6a72f2f5e00048c9011b02002d6c90b0b1605eec712d875a08f8e7769694604c269339397205736893d3d7a0024cc907150e056ca5b2e45a1033f4a123465f0080ac30e153102f2b96317d17099c6295151a20d8ae13818156033aeb13f3f2a02b56ad2b2b560276cab1d573a083ac29359f6a00ea6c1191932013dab716214d032cda255551100876c5131326013cec127271a) (by decide +kernel)

theorem block5248 : ∀ j : ℕ, 5248 ≤ j → j < 5248+128 → Good (8*j+7) :=
  rows_sound (a := 0x2997b2275b2700096cf05050a05eec792d875a03f754213ab5f0006ccf03090603846a931316201d9dbe3939130171bae0d415b006c6cb111122000bdce030715093d50691911d049d4711e69870020dce0f0f0500036cf03030600195ce0f0f030a06e716f6f4a08dcc1737a56e0b5351e8d8d2f0000ccf01030200006cf01010202766b5292952021debf33332203cf6a533336607cc57675752700aaab50f0f620678c6d2f8d5e046e69d37376e08dcc1537a56e027b4a3164d6300c66c717172e007ecc90d271a0041acb0a0f23002d6cd0b0b1600d20bf154b0e003b1be05510706f967745458a0668a3f324baf0024ccd07150e0a176255353a602d0cab1f5d3e019d74e1515bd0036bca051923070cb7237697d06342934d6e37014acbf153f2a0b5351a8d8d2f0708c5f3193620375fa62d692d0103ec5213112023a6b727274e000bdce090903056ca632e45a104853361773a105d06893f3f7e0402c99256f4a00876c913132600546cb0f0f1e099cf1a4baf4b06c87723f933f03bcd2e1b3fbd056ac812b815608dcc0d37a56e001e6cd0909120003fce030703033c6ab2f2f5e09246474f4f9e00627ca0f230f0330ca521634208af6534d4d9a00015ce03030105ed43d22779902016b925254a0396c9f23694602b56b12b2b5600dddc627270d0242d8615319301116c31b1b36099c6375151a2015d2c12639150012ccd050f0a03ea64f63a20908dcc0337a56e083ac37359f6a003cccb091b12003f0c712310300288bd03510600126cd07070e0493ea94b4b32010ecc1133926013b6c11d1d3a005becb15150e06ddd667d7d1901545be37370b0708c5d31936201986bd21214200a56c715152a01d4cb7194b320668a3b324baf003f6cb0d0d1a02541421133bb057368d3d3d7a01a5ec12d2d1e009ab9a0f87050097ec91b1b1200096cd05050a0b5350e8d8d2f032cd6a1199550006ccd030906058d786398539006c6c911112202766b329295201770bb1e4b190b23e5d75754e013efaa095151005acc90b21160002acd02030700036cd03030600d8cc3113322069367b43438604917a63f3f510001ecd03030205d06873f3f7e00006cd0101020c4fe477b7b5202d0ca91f5d3e05955926363210a06e6d6f6f4a0630681414182) (by decide +kernel)

theorem block5376 : ∀ j : ℕ, 5376 ≤ j → j < 5376+128 → Good (8*j+7) :=
  rows_sound (a := 0x12cd1050f0a04272ad3f5a2d00dddca27270d09246514f4f9e019d7561515bd03b3a93263985003cccf091b1200126d107070e0704d866f6f250631f4e23917d083d6654b4b960709e975d5d3e02016bd25254a005becf15150e032cd7211995501eff021717cf080255287871b00129ce011b1b018ccbf17452e033c6af2f2f5e08dcc2737a56e003f6cf0d0d1a00a56cb15152a003cfca27270107f9e8d63634200096d105050a056ca692e45a10276cb31d573a0006cd103090603057b62d374b01686c31f1f3e01986c121214204ab5aa4b552d05ed447227799006c6cd11112200834c90a232d0002ad102030700036d1030306000d2cb030332005accd0b21160a956135555aa0001ed103030205d068d3f3f7e00006d101010203dfeb345452e0108bba0b374d02a4ebd393926004adce151b0703846ab3131620a956115555aa01770bf1e4b1900483ce0b151900129ce030921021dec133332203183b62d4141099c6415151a200048cf011b02002d6cf0b0b16093d51a91911d03345b24b4b19083d6634b4b960a1762f5353a60024ccf07150e03f754613ab5f04c269b3939720668a45324baf0064ac307174603cf6a73333660d8ae3581815602f76b12d2d5a076267347478e025e6934d7e07015c9920d278f000d2cd010e2308dcc2137a56e046e69f37376e041d6a335356a04ecc8d297b520017acf0609150a956075555aa0203ab34b4b0a02d0cad1f5d3e00546cd0f0f1e00405ce1515070a1762d5353a600ea6c71919320709e955d5d3e001e6cf090912019d7521515bd013cec727271a08dcc1f37a56e079ec53339966083ac3f359f6a00111ca01310907f9e8b636342002dfc607073f0556ea551513606342954d6e370678c6f2f8d5e01bbab51a275b097ad5a81812b04ed59e5d5d1f01db5ba41410d06f967945458a0012ccf050f0a0402c9b256f4a01116c51b1b3602b65b645451700717b60b0b63083d6614b4b960628e9d57573a00126cf07070e02b56b32b2b56018ccbd17452e01ec3a20f4b6906ddd6a7d7d190276cb11d573a037748f1a5b7505196953b3b76010ecc3133926013b6c31d1d3a069367f43438600d89c20f233f00a56c915152a003f6cd0d0d1a099cf224baf4b0708c6131936201686c11f1f3e) (by decide +kernel)

theorem block5504 : ∀ j : ℕ, 5504 ≤ j → j < 5504+128 → Good (8*j+7) :=
  rows_sound (a := 0x2766bb2929520822f6245a1450396ca723694600546d10f0f1e004eccf071e2300876cf131326001e6d309091203345b64b4b19099c64b5151a208af6614d4d9a0014ad30f0f0205ed44f22779900ea6cb191932083ac4b359f6a02d1eb54d4d12089e5727b7b29013cecb27271a00d2fa20f0f8702f76b52d2d5a0c4fe597b7b52000d2d3050512076267947478e044fdaa57571d0a956275555aa000e1d2031b050020dd2071909023a6bd27274e05d06913f3f7e074043b2d6ea5065d47b31628500126d307070e01eff1e1717cf0173e5d0555aa099cf364baf4b02d0cb11f5d3e01116c91b1b3600e3dbe09512d005bed115150e08dcc3137a56e041d6a735356a009edce21210b011f6150b16d1046e6a337376e03f754e13ab5f0474c9927754e003f6d10d0d1a00e2ecd212116056ca6d2e45a100096d305050a00273d20b1309010ecc7133926013b6c71d1d3a0708c693193620097ecf1b1b1206936854343860678c752f8d5e00168bf015a0501cb6c12323460647d92696923006c6cf11112200036d303030600222d115150201986c321214201a5ec72d2d1e005accf0b21160000cd301030200006d3010102001fbd2090d0d00177ce05052d04ed5a25d5d1f01d9dc23939130330cab21634205eec7f2d875a01d4cbd194b3206342994d6e37011f60d0b16d100d8cc91133220a956215555aa0222cb91b513602a4ebf39392600762cf151e0f002d6d10b0b1603dfeb545452e007eccd0d271a00c66cb17172e0396ca52369460024cd107150e083d6674b4b96058d78e39853901a94b7123f5103846ad3131620471f9e33773301482bb19195a02766b9292952009e7ae0d0d7505196993b3b7600c06790912ab0a06e776f6f4a000bdd209090305d068f3f3f7e03774931a5b750080acb0e15310017ad1060915002eed10f0f0a08af65d4d4d9a063ab322dbd3f0c4fe557b7b5200546cf0f0f1e00876cd1313260000fd201010900023d2010507001e6d10909120d8ae3b81815600ea6c919193204c269d3939720014ad10f0f02099c6455151a20630689414182056ac872b815601eff0e1717cf023a6bb27274e083ac45359f6a041d6a535356a046e6a137376e001cecb01212a00651c207154d093d52291911d089e56e7b7b29) (by decide +kernel)

theorem block5632 : ∀ j : ℕ, 5632 ≤ j → j < 5632+128 → Good (8*j+7) :=
  rows_sound (a := 0x1d0162058787083d66f4b4b9602b56bb2b2b560024cd507150e007ecd10d271a046e6a737376e009aba60f870500c66cf17172e033c6b52f2f5e0c4fe5f7b7b5200a8ccf0f2d1e024eab31e2d69063421b3737c60668a55324baf000bdd6090903021dec73333220a956335555aa0b166175757ae0708c6f319362099c6515151a2002eed50f0f0a02166a90f5f5a0002dd601090503bcd4a1b3fbd083ac51359f6a0000fd601010900546d30f0f1e089e5767b7b29001e6d509091200876d1131326015277e1313ab08dcc3b37a56e0a176435353a600015d603030102766bd292952063068f4141820493eb34b4b320b23e6f75754e00ea6cd191932056ac8d2b8156048534e1773a10a956315555aa013cecd27271a03846b131316206f968345458a0012cd5050f0a0396ca9236946069368943438606342153737c6027c9b219613f0beeb62737d5501eff2a1717cf00126d507070e003ccd3091b1200dddce27270d02f76b72d2d5a083d66d4b4b960c4f50293933105ed453227799023a6bf27274e08dcc3937a56e0bd421555aa5f01116cb1b1b360203ab94b4b0a0678c792f8d5e0a176415353a602832a523237e000d2d5070a05003f6d30d0d1a013dac316214d00096d505050a05eec832d875a058d79239853900a56cf15152a0984c0139ab72063420f3737c602599721923af02016c125254a010ecc9133926013b6c91d1d3a0b166055757ae018ccc317452e00036d5030306006c6d111112200222d315150203c4b8e2393310001ed50303020000cd501030200006d501010201686c71f1f3e074e57a69872301a5ec92d2d1e01986c52121420b5353a8d8d2f0675c3b46bd2302b56b92b2b560668a51324baf0a1763f5353a6033c6b32f2f5e05ed4512277990556eab51513600c067d0912ab0276cb71d573a00d8ccb113322002d6d30b0b16099cf3a4baf4b063068d4141820779a053651bd007eccf0d271a06f968145458a00c66cd17172e02a4ec139392603b3a9726398500a8ccd0f2d1e021dec53333220693687434386048534a1773a104ecc93297b520987f7a5b5b7505736973d3d7a056ca6f2e45a100465ce052d190e6582b757e750647d5a31af3f0402ca1256f4a01275ca2d2d0f002eed30f0f0a0708c6b319362) (by decide +kernel)

theorem block5760 : ∀ j : ℕ, 5760 ≤ j → j < 5760+128 → Good (8*j+7) :=
  rows_sound (a := 0x6c6d511112200006d901010200e85ce151b3b010eccd133926013b6cd1d1d3a005acd50b21160402ca7256f4a00d4acd121b3f0017ad706071b03b3a9d26398502016c525254a004add6151b07018ccc717452e03c4b761569930647d9a69692301db5aa0d754101686cb1f1f3e01014c90e313f0630693414182002d6d70b0b1602d0cb71f5d3e01986c9212142071706f42a5370d8ae4f8181560024cd707150e035285312bd3f00d8ccf113322076268147478e0779a293651bd0b535468d8d2f01527821313ab00c66d117172e003ded105360f0708c733193620a9563b5555aa089e57a7b7b2902b56bd2b2b5605196a13b3b76032cd7e11995506f968745458a041d6ad35356a01d4cc3194b320018fce01133f021dec933332202a4ec5393926033c6b72f2f5e093d53e91911d00405d615150700546d50f0f1e001e6d709091200483d209310b025415e1133bb00876d31313260822f6a45a1450668a59324baf0a176495353a600129d6030b1b05ed4592277990b166235757ae078038a4d853f06d2f9e4d4d6305d06973f3f7e03dfebb45452e00ea6cf191932099c6555151a20013bd6071b030012cd7050f0a02766bf29295204ab5b24b552d0678c7d2f8d5e00087d603031b00063d6031b01019e6c71a412d00126d707070e0493eb54b4b320b166215757ae00746a9070e85056ca752e45a102f6aa9223377092465f4f4f9e002accf02391300df2d123231203846b331316201d019e0f378700159d60509170010ed7090906003f0d112310303b3a9b26398501116cd1b1b360396cab236946003f6d50d0d1a00096d705050a097ad6a81812b00054d7020709057369b3d3d7a00e2ed121211604ecc97297b5200a56d115152a08dcc3f37a56e013dac516214d0097ed31b1b12017b5ca3333110002ad702030700036d70303060020dd60f0f05010eccb133926006c6d31111220001ed703030202016c325254a00006d7010102001efd6090b0f005acd30b211604d859a69691501bbabd1a275b00ce4b3056e2d08af6674d4d9a0704d8e6f6f2501686c91f1f3e01cb6c523234602b65be4545170b1661b5757ae01986c721214200f99ae0b21790315b8a135f850984c1939ab720c4f516939331002d6d50b0b1600762d3151e0f) (by decide +kernel)

theorem block5888 : ∀ j : ℕ, 5888 ≤ j → j < 5888+128 → Good (8*j+7) :=
  rows_sound (a := 0x97ad7281812b0c4f53293933100096db05050a003f6d90d0d1a009edd621210b0006cdb030906046e6ad37376e01068bd0a692306342353737c601116d11b1b360020ad9061d090013bda05150700e2ed52121160002adb02030700036db0303060330cb52163420020dda0f0f0505ad21d19969b0001edb0303020000cdb01030200006db010102006c6d7111122001efda090b0f07cc58a757527023a6c527274e017b5ce333311005acd70b2116083d6774b4b96010eccf133926013b6cf1d1d3a06f968b45458a004a4d709162102f76bd2d2d5a0474ca327754e06342333737c602f6aad22337705d069b3f3f7e071707342a53701db5c641410d002d6d90b0b16018ccc917452e01a5ecf2d2d1e01686cd1f1f3e0471f1a1199990024cd907150e011f63b0b16d104812352dcd1e01cb6c923234601986cb212142007ecd50d271a00d8cd11133220c6632e63ab510709ea35d5d3e010ef9a11119900c66d317172e02b65c245451702d0cb91f5d3e00a8cd30f2d1e01d9dca39391300021da01030b03cf6b3333366002eed90f0f0a0002dda0109050b1662f5757ae02e89121339d1057369f3d3d7a07ce67d4949920c4fe677b7b520242dc63f3f15001e6d90909120678c812f8d5e01d4cc5194b32063069541418200015da03030100876d51313260b9a6015959b2029d6c73136330984c2d39ab7206c87863f933f0276cbd1d573a02e890e1339d1033c6b92f2f5e00627d60f230f03f755e13ab5f05196a33b3b760b5354a8d8d2f083d6754b4b9600ea6d119193202997be275b2701ed18a31a107076268347478e013ced127271a046e6ab37376e00126d907070e00339d2050f370556eb1515136003ccd7091b12099cf4a4baf4b0069acf0a410d02766c12929520704d926f6f250a9563f5555aa00dddd227270d0708c7531936202e89021339d1099c6595151a20a06e836f6f4a0171bba0d415b0a1764d5353a600129d6011b1b09246634f4f9e00096d905050a097ad6e81812b01116cf1b1b360006cd90309060471f0a1199990557312197daf04d850215bd6900e2ed3212116003b6c3050a5f00a56d315152a04ed5aa5d5d1f023a6c327274e00036d9030306025e69f4d7e07027c9b619613f02f76bb2d2d5a08dcc4537a56e) (by decide +kernel)

theorem block6016 : ∀ j : ℕ, 6016 ≤ j → j < 6016+128 → Good (8*j+7) :=
  rows_sound (a := 0x1d4cc9194b3203078a32f8d1600126dd07070e083ac63359f6a00ea6d51919320278dc24b4b0f044fdb657571d03cf6b7333366013ced527271a00c0fd615311500339d6050f37006a5da1b1b09097ad7681812b0b9a6275959b20010edd0909060709ea75d5d3e014accf153f2a06f968f45458a00dddd627270d07674192685ab00096dd05050a0c4f53a939331003f6db0d0d1a0006cdd0309060a32c0f3bb17603b3aa32639850b3670a51bd5100333d6031b31056ca7f2e45a1024eabb1e2d6908dcc5137a56e0a176575353a600036dd03030600e2ed7212116083d67b4b4b9600a56d715152a0001edd0303020000cdd01030200006dd010102089e5827b7b2901068bf0a6923006c6d911112204ecc9f297b5201eff461717cf08af6734d4d9a00c0fca073f3f005acd90b2116046e6af37376e102de0d8d8d5e06306994141820b9a6235959b20708c7b31936204c26ab393972013b6d11d1d3a0493ebb4b4b32013dacb16214d00d4ad1121b3f0b535528d8d2f002d6db0b0b160a956495555aa03d3bba375f2d0b166395757ae00762d9151e0f0024cdb07150e0041ad90a0f2302f76bf2d2d5a102de058d8d5e01686cf1f1f3e07f9e9d6363420d8ae59818156007ecd70d271a0e65849757e750168fd223232d00d8cd311332201986cd2121420668a63324baf00c66d517172e04ed5ae5d5d1f05ed46322779900a8cd50f2d1e0984c3739ab7201bbac31a275b076740b2685ab0b9a61f5959b20396cb1236946076268747478e05d069d3f3f7e00405da151507001e6db09091200546d90f0f1e0628ead57573a02d0cbb1f5d3e080256a87871b0402cab256f4a07674052685ab00876d7131326021decd33332201275d22d2d0f03cf6b533336601db5ae0d754101d4cc7194b3202b56c12b2b5609e70014ec34100026db0102130557326197daf0012cdb050f0a03b3aa1263985079ec6d33996600dc86f07bd0e08dcc4d37a56e00ea6d31919320471faa33773300126db07070e05736a13d3d7a0647d9e6969230222cc31b5136033c6bb2f2f5e007c5d60d1b270987f865b5b75014accd153f2a02e891e1339d1041d6b135356a024eab91e2d69005bed915150e0010edb090906063069741418200df2d523231205ed461227799) (by decide +kernel)

theorem block6144 : ∀ j : ℕ, 6144 ≤ j → j < 6144+128 → Good (8*j+7) :=
  rows_sound (a := 0x2f76c32d2d5a0a8ed229b9b1f0203ac54b4b0a00168cd015a050485a972a3f9303f2aa769690e00876db13132604c26af39397201275c20f236904ecca3297b520d55d1a9999330d8ae618181560012cdf050f0a01275d62d2d0f00d68bd0d167507674292685ab0c216135b5bb6021ded133332200087de03031b00126df07070e097ad7a81812b00111da013109063069d41418201eff4e1717cf0a1765d5353a600ea6d719193202a4ecd39392601d4ccb194b3203bcdbe51511b04ed5b25d5d1f02d0cbf1f5d3e0b9a6315959b208dcc5737a56e0a956515555aa02b56c52b2b56089e5867b7b2900237de09150900096df05050a03774a51a5b75002dfd607073f003f6dd0d0d1a00273de0b1309070cb8e37697d03cf6b93333660a32c213bb17600a71c6091b630c2160b5b5bb60276cc31d573a0402caf256f4a00036df0303060668a69324baf092466f4f4f9e0020dde0f0f050001edf03030201116d51b1b3600006df0101020704d9a6f6f2501482d52332190c216055b5bb60709ea95d5d3e006c6db11112202766c729295203183c62d4141024eabd1e2d6907ce685494992005acdb0b2116072159e51793b0b166415757ae041767d15857e00234d9122f01041d6b535356a03b3aa526398500177da05052d06f969145458a004ceb9027b0f010ecd3133926002d6dd0b0b16102de1f8d8d5e05736a53d3d7a00d4ad3121b3f00156dd031312023a6c927274e0647da269692303345c24b4b19009f6b70a117d0a8ed169b9b1f020289f0e9331046e6b137376e0330cb92163420a32c1b3bb176007ecd90d271a01686d11f1f3e0a06e8b6f6f4a018cccd17452e02016cb25254a00d8cd511332202e892e1339d100c66d717172e002eedd0f0f0a01986cf21214201cb6cd2323460b535568d8d2f0a32c193bb1760003fde0307030089dd2073f230002dde050501001e6dd0909120926d8e69773f00546db0f0f1e00015de030301056ac992b815601bbac51a275b0a9564d5555aa099cf564baf4b08af6754d4d9a00876d913132602f6ab12233770708c7d31936202783a6115577102de198d8d5e03774a31a5b750b9a6295959b200627da0f230f0012cdd050f0a0474ca727754e02d0cbd1f5d3e099c6635151a2004bfce090951) (by decide +kernel)

theorem block6272 : ∀ j : ℕ, 6272 ≤ j → j < 6272+128 → Good (8*j+7) :=
  rows_sound (a := 0x8af67d4d4d9a00084e10116090d55d2a999933002eee10f0f0a056ac9f2b81560036bde051923023a6cd27274e0a06e916f6f4a00c66db17172e0002de2050501000a8e1021507001e6e1090912080257687871b00015e2030301018ccd117452e00546df0f0f1e0709ead5d5d3e02016cf25254a01986d32121420471fb233773305d06a53f3f7e01cb6d1232346056ca872e45a108aa2935b824100876dd13132608dcc5d37a56e093d55a91911d089e58a7b7b290012ce1050f0a0330cbd21634202f76c52d2d5a0471f3e1199990a32c2f3bb176002f4df06151b038d95e154dbd00126e107070e046e6b537376e0103ed92131120081fde15151b03846bf313162021ded333332201ed19631a107003ccdf091b1202b65ca45451700717ca0b0b6300ea6d91919320647da669692304c26b139397205196ad3b3b760678c8d2f8d5e00339da050f3702a4ecf393926003b1da03232d00096e105050a06f969545458a04ecca5297b520006ce1030906003f6df0d0d1a00dddda27270d03f756e13ab5f055733e197daf099cf5e4baf4b08af67b4d4d9a02b56c72b2b560002ae102030700036e103030609246734f4f9e03c4b6e31bd1502e893a1339d10c2161f5b5bb60000ce101030200006e10101020097edd1b1b1200222df15150200a56db15152a01116d71b1b36034bcab3287190276cc51d573a006c6dd1111220a06e8f6f6f4a00465de1919050b9a6375959b20628eb357573a005acdd0b21160c2161d5b5bb60c4f5469393310ed120f77aa55033c6c12f2f5e0402cb1256f4a02766c92929520d8ae638181560471f3a11999900129de030921002d6df0b0b1603dfec545452e00834d90a232d024eabf1e2d69010ecd5133926013b6d51d1d3a00762dd151e0f076742d2685ab083d6814b4b9605d06a33f3f7e01068c30a69230ed120977aa550a1765f5353a6083ac69359f6a041d6b735356a023a6cb27274e007ecdb0d271a0d55d1e9999330c216195b5bb6068825393930e06342ab4d6e3701686d31f1f3e002eedf0f0f0a00d8cd711332200c66d917172e018cccf17452e0678c8b2f8d5e02016cd25254a0493ebf4b4b32076742b2685ab001e6df0909120c4fe737b7b5201cb6cf23234600546dd0f0f1e09e702b4ec341) (by decide +kernel)

theorem block6400 : ∀ j : ℕ, 6400 ≤ j → j < 6400+128 → Good (8*j+7) :=
  rows_sound (a := 0x89fa093a57cb05196b13b3b7601dc7d2214d210249f121919e1089fa073a57cb0cab6115d5dba0276cc91d573a089fa053a57cb00746b9070e8508dcc6337a56e010ecd9133926013b6d91d1d3a0d8ae6b8181560cab60f5d5dba02766cd2929520ae6c033db77a007ecdf0d271a03cf6bf333366044fdbe57571d0249f0e1919e1033c6c52f2f5e104c7127777990984c5139ab72079ec7d339966097ad8281812b013dad316214d001e6e309091200d8cdb1133220a9565d5555aa01686d71f1f3e0a32c393bb17600546e10f0f1e01545d637370b00465de052d190678c912f8d5e0a176675353a601014d50e313f018ccd317452e06306a34141820249f061919e101986d521214200876df13132603774ab1a5b750012ce3050f0a01cb6d32323460e9f70e6379a5076269347478e07f9ea76363420708c87319362002f4e106151b00126e307070e000f0e3060f05056aca12b815601275da2d2d0f074e5926987230089dde2323070493ec34b4b320709eaf5d5d3e003cce1091b1202f76c72d2d5a058d7a6398539104c7027777990330cbf21634200d89c605514d00ea6db19193205d06a73f3f7e041768515857e099c66f5151a200096e305050a01770d31e4b19009e7c20d0d7503846c1313162083ac6f359f6a003f6e10d0d1a0a9565b5555aa02a4ed139392600c06d509393609246774f4f9e01d4ccf194b320002ae302030700036e30303060b535628d8d2f05736ab3d3d7a0375f7a0f87870020de20f0f050000ce301030200006e3010102002e2df0929060668a71324baf05196af3b3b7600e2edd21211602b56c92b2b5600a56dd15152a02d0cc31f5d3e0a61d7287872d006c6df11112200084d901034208b589f5b625b083d6854b4b9602028a50e9331005acdf0b21160222ccb1b5136102de358d8d5e07cc59675752704d85aa69691504ed5b65d5d1f0276cc71d573a06f969745458a00177de05052d002d6e10b0b160b1664d5757ae0a32c333bb17603cf6bd3333660822f7e45a1450024ce107150e0708c8531936202766cb292952017b5d6333311033c6c32f2f5e013b6d71d1d3a0628eb557573a01a94c9123f51099c66d5151a203dfec745452e0557342197daf0474cad27754e0018fda0115390c216275b5bb6) (by decide +kernel)

theorem block6528 : ∀ j : ℕ, 6528 ≤ j → j < 6528+128 → Good (8*j+7) :=
  rows_sound (a := 0x56ca8f2e45a106306a7414182089fa213a57cb005ace30b211601116dd1b1b360b5356a8d8d2f07f9eab63634206ddd927d7d190ae6c213db77a0108bd20b374d002d6e50b0b1601d01b20f37870a956635555aa0125ad312571b07674452685ab0024ce507150e02b56cd2b2b56056aca52b8156089fa1f3a57cb00762e3151e0f097ad8681812b0041ae30a0f23083d68b4b4b960003fe601090905d06ab3f3f7e076269747478e00762df09321b0249f221919e100156df030639010ecdb133926013b6db1d1d3a07ce691494992007ece10d271a04c26b739397200023e60105070003fe603070308dcc6737a56e05736af3d3d7a1195e0b93936202766cf292952001e6e509091200015e603030101a5edb2d2d1e00c66df17172e0014ae50f0f0200d8cdd11332200546e30f0f1e0396cbd23694607674432685ab01686d91f1f3e03dfecb45452e0b8927569964b0ed4e5b87875a0ae6c1b3db77a08aa2995b8241023a6d127274e01ec3b623870f00876e11313260a1766b5353a6018ccd517452e04d85ae69691501986d721214200627e20f230f01eff5e1717cf00126e507070e0628eb957573a01cb6d52323460c216375b5bb60a32c3f3bb176027b4bf164d630b3673e51bd5103345ca4b4b19089fa173a57cb003cce3091b120402cb7256f4a008b9de0b311d0b166555757ae104c71e7777990cab61b5d5dba006a5e21b1b09005bee315150e07674412685ab00096e505050a021ded7333322041d6bd35356a0b9a6475959b2013cedd27271a02f76c92d2d5a003f6e30d0d1a0678c932f8d5e0041acd01315a083d6894b4b96029979e0d75750002ae502030700036e503030602b65ce4545170242dd23f3f150709eb15d5d3e0001ee50303020000ce501030200006e50101020668a75324baf03846c331316207ce68f494992015c9ae0d278f0097ee11b1b12014acd7153f2a00e2edf2121160708c8931936200a56df15152a089fa0f3a57cb006c6e111112200465e21919050c4f55293933101116db1b1b360c6635263ab51005ace10b211603b3aad26398502b56cb2b2b56071708542a5370b9a6455959b20278dca4b4b0f02b117a15bd2302d0cc51f5d3e002d6e30b0b16000d2df030332032cd921199550222ccd1b5136) (by decide +kernel)

theorem block6656 : ∀ j : ℕ, 6656 ≤ j → j < 6656+128 → Good (8*j+7) :=
  rows_sound (a := 0x76269b47478e010efae1111990ed123f77aa55004bfda090951027b4c3164d630d386095f5fbe0097ee51b1b120021ce70a1b0500c06db093936083d68f4b4b9600e2ee321211601db5be0d7541006c6e511112202a4ed739392606936a54343860d386015f5fbe0a06e9b6f6f4a005ace50b2116093d56a91911d01d4cd5194b32034bcb532871901116df1b1b3600048e7011b02002d6e70b0b16080258287871b0b5356e8d8d2f0b1665d5757ae0330cc52163420024ce707150e05ad25319969b0beeb86737d55068826793930e02e89521339d103846c7313162076744b2685ab0041ae50a0f2304e819a219357099cf6e4baf4b083ac79359f6a0a956675555aa0187ed739420b02b56cf2b2b560686a83878712102de498d8d5e0cab62d5d5dba06306a94141820709eb55d5d3e007ece30d271a013b6dd1d1d3a0668a7b324baf046e6bd37376e07cc59e75752702d0cc91f5d3e001e6e7090912024eab71e238700405e6151507056ca912e45a105955b6636321000c6e70b120100c66e117172e00546e50f0f1e1195e1f93936200a8ce10f2d1e02766d129295202997ce275b2700465e2052d1905d06ad3f3f7e025417e1133bb01686db1f1f3e04c26b93939720012ce7050f0a01a94cf123f5100876e31313260013be6071b03015279a1313ab003b6d3050a5f03dfecd45452e00126e707070e023a6d327274e102de478d8d5e03cf6c333336601986d92121420ae6c273db77a0089dd605512300b13da092d3f00a32e11d2d0a02016d525254a01cb6d72323460704da66f6f2501275de2d2d0f0a956655555aa0103edf213112000d2e7070a05099c6775151a2005bee515150e00096e705050a06936a34343860708c8d3193620006ce703090600ea6df1919320e66d0a9f9f3504eccad297b52003f6e50d0d1a013cedf27271a0064adb07174608aa29b5b82410002ae702030700036e70303060c2163d5b5bb60822f8645a1450402cb9256f4a0001ee70303020000ce701030200006e701010202f76cb2d2d5a0493ec74b4b320b23e8d75754e041d6bf35356a01bbacf1a275b0ae6c233db77a0097ee31b1b1200762dd06312d093d56691911d00e2ee121211601275ca0f236900a56e115152a006c6e3111122089e5927b7b29) (by decide +kernel)

theorem block6784 : ∀ j : ℕ, 6784 ≤ j → j < 6784+128 → Good (8*j+7) :=
  rows_sound (a := 0xa32c513bb1760984c6339ab7200036eb0303060013bea051507015c9b60d278f0a06b925175750001eeb0303020d386215f5fbe00006eb0101020708c9331936204c26bd39397203cf6c7333366009ede621210b05d962379c60b079ec893399660396cc323694602f6ac12233770ed4e6787875a00627e2052d2d05d06b13f3f7e06f96a345458a056acab2b815608dcc7137a56e05196b93b3b7600e2ee5212116006c6e711112200a56e515152a021b1c6192d73033aed53f3f2a01332d93f3f06005ace70b21160ed124577aa550085ecd03336602a4ed93939260a176755353a6002d6e90b0b1603f2ab569690e01116e11b1b36099c67d5151a20628ebf57573a0024ce907150e0b535728d8d2f0647db26969230678c9b2f8d5e042729d2d2da207674512685ab000bdea0909030cab6375d5dba0704daa6f6f250ae6c353db77a076269d47478e0402cbd256f4a041d6c335356a099cf724baf4b04eccb1297b5205ed47f2277990330cc7216342002eee90f0f0a00023ea01050706936a74343860e66d269f9f3503846c93131620a9566b5555aa0249f361919e1010ecdf133926001e6e90909120a06e9d6f6f4a02541821133bb0b9a6555959b2089fa333a57cb000c6e90b12010c216475b5bb601482d519195a00546e70f0f1e00c66e317172e0ae6c333db77a02e89561339d10d386175f5fbe00d8ce111332202d0ccb1f5d3e03bcdca51511b104c7367777990012ce9050f0a046e6bf37376e0276ccf1d573a076744f2685ab00876e513132602166c10f5f5a06306ab41418200126e907070e00627e60f230f0080ae30e15310a176735353a600ce4c9056e2d089fa313a57cb05cfda67373170e66d229f9f35003b6d5050a5f0d386135f5fbe1195e2993936201986db21214206f96a145458a04a1f02a5a50507b0c0b2396af033c6cb2f2f5e083ac7b359f6a0c216455b5bb600096e905050a01d018605878703b3ab326398503cf6c5333366056ca932e45a10396cc123694603c4b9215699301d9dda393913003f6e70d0d1a05736b33d3d7a0a32c4b3bb1760a61d7e87872d00036e90303060678c992f8d5e05d961379c60b0d3860d5f5fbe03345ce4b4b190000ce901030200006e901010200ddde227270d0375fc62d692d) (by decide +kernel)

theorem block6912 : ∀ j : ℕ, 6912 ≤ j → j < 6912+128 → Good (8*j+7) :=
  rows_sound (a := 0x96ed05050a02766d729295202d0ccf1f5d3e0006ced03090603bcdce51511b06342693737c602783ba11557701986df21214206d2fba4d4d630c216515b5bb6003f6eb0d0d1a0002aed02030700036ed030306023a6d927274e0678c9f2f8d5e04718cf41464100ea6e51919320000ced01030200006ed01010207626a147478e013cee527271a0cb077e69698701d9dde39391303774b71a5b7502e895e1339d10a956715555aa00ddde627270d033c6cf2f2f5e0984c6739ab72021dedf33332201ec3c60f4b690097ee91b1b120ae6c3f3db77a00181ea05072303f75c25f5f1308dcc7537a56e00465ea191905006c6e91111220485a7f2a31bd00a56e715152a07ce69b49499201770dd1e4b19005ace90b211604c26bf393972083ac81359f6a0396cc5236946002d6eb0b0b1602f6ac322337700129ea0309210c2164f5b5bb600156eb0313120024ceb07150e01116e31b1b3604ed5c25d5d1f093d57291911d05cfdaa7373170e66d329f9f350cab63f5d5dba05196bb3b3b7602b65d645451701d4cd9194b3202f76d12d2d5a102de558d8d5e05736b73d3d7a0b9a65b5959b2099cf764baf4b06f96a545458a0017aeb060915002eeeb0f0f0a0007ee70131020278db20f874b0628ec157573a0087ae70e1f23079ec8b339966007ece70d271a0249f3e1919e1001e6eb09091200651de07154d012d2bd4979020984c6539ab72010ece1133926013b6e11d1d3a041d6c535356a089e59a7b7b290330cc921634200546e90f0f1e1195e359393620a32c533bb17600c66e517172e0822f8e45a145056ca972e45a100a8ce50f2d1e006aee32d2d020012ceb050f0a0ba0c013fbd7e09e70554ec341048537e1773a1032cdca55551102028b10e933100876e713132600126eb07070e08f8ea96969460d55d4e99993301686df1f1f3e0e66d2e9f9f3502d0ccd1f5d3e0173e8b0555aa013dadb16214d02766d52929520b9a6595959b2074e59e6987230013bea030f15003cce9091b120058edd124f0301014dd0e313f046e6c137376e0668a81324baf07ce69949499200096eb05050a018ccdb17452e083d6934b4b96023a6d727274e0ae6c393db77a05d962579c60b08aa2a15b824103dfed145452e01cb6db232346003f6e90d0d1a) (by decide +kernel)

theorem block7040 : ∀ j : ℕ, 7040 ≤ j → j < 7040+128 → Good (8*j+7) :=
  rows_sound (a := 0xa06ea56f6f4a09bfa31a5a516092468d4f4f9e02b56d72b2b560628ec557573a05d06b73f3f7e01686e31f1f3e01db5c60d75410557366197daf00096ef05050a01b3ca509a63103846cf3131620006cef030906002fdee0f1109130ce039999660cab6495d5dba056acb12b8156104c74a7777990278db60f874b0402cc3256f4a003f6ed0d0d1a00036ef030306032cda211995501986e121214200b13e2092d3f0276cd51d573a0000cef01030200006ef0101020020dee0f0f0500ea6e719193200195ee0f0f030089dde055123023a6db27274e01cb6df232346001efee090b0f001fbee090d0d02016dd25254a1195e419393620a956755555aa00e3de62d2d0904eccb7297b520474cbd27754e0097eeb1b1b120471fc233773308dcc7937a56e0dc86176161c20668a87324baf002dfe607073f006c6eb11112200e2ee92121160b3675a51bd5100a56e915152a05cfd1217cf73005aceb0b21160c216555b5bb6089e59e7b7b29002d6ed0b0b16005e8e5063f1508f8ead6969460b23e9975754e06936ad4343860024ced07150e0678ca12f8d5e06ddd9e7d7d190cef71657cb57056ca9b2e45a101116e51b1b360d8ae7f818156014ace1153f2a0ba0c233fbd7e044fdca57571d0041aeb0a0f23092468b4f4f9e0822f9245a1450d386335f5fbe04c26c13939720e66d3a9f9f350017aed060915002eeed0f0f0a01d4cdb194b3201bbad71a275b0002dee0505010a06ea36f6f4a06306b141418202f76d32d2d5a00015ee030301001e6ed0909120779a6b3651bd05cfd0617cf73089fa433a57cb07ce69d494992027b4c9164d6305196bd3b3b7608af6914d4d9a04a1f2ea5a505010ece313392600546eb0f0f1e017b5e233331105ad26119969b05736b93d3d7a1195e3d93936200c66e717172e099c6835151a20012ced050f0a00a8ce70f2d1e0dc86076161c20987fa25b5b7500d8ce51133220dc86056161c203057d62d374b00126ed07070e00876e9131326097ad9281812b0b166695757ae03846cd31316203051da3939310402cc1256f4a0ba0c1d3fbd7e0647db669692301686e11f1f3e0cab6435d5dba00708c305870a0010eed0909060d3862f5f5fbe0cef70257cb57013dadd16214d01998e3272a2700a32e71d2d0a) (by decide +kernel)

theorem block7168 : ∀ j : ℕ, 7168 ≤ j → j < 7168+128 → Good (8*j+7) :=
  rows_sound (a := 0xd8ae858181560396ccb2369460125adf12571b0471f6a11999900876ed13132605955c263632102f6ac922337701a5ee72d2d1e04c26c5393972020d0df324b1500f99ce0b217905eecad2d875a0e66d469f9f3506936b1434386003ccef091b1200b2edd0635510ed4e7587875a00096f105050a00a95ca071b8100054f102070901686e51f1f3e005beef15150e01482dd19195a02b56d92b2b5607674632685ab0222cdb1b513606d29522d51cf0678ca52f8d5e0a32c613bb17600036f1030306013dae116214d0d3863f5f5fbe06306b54141820001ef10303020000cf101030200006f1010102056ca9f2e45a10668a8b324baf01986e321214202c37de31313f02766db29295200ea6e9191932018cce117452e079ec93339966071709942a537013cee927271a0276cd71d573a0a956795555aa031a1ca4d690f01cb6e1232346023a6dd27274e0f82516a5a53703bcdd251511b02016df25254a01d9de2393913056acb32b815600465ee191905002caeb063307006c6ed11112207ce6a149499200e2eeb21211600d2fc60f0f8700a56eb15152a005aced0b21160ed125777aa55002d6ef0b0b160d8ae8381815601eff761717cf0cab64d5d5dba104c74e77779906f96ab45458a07cc5aa7575270cef72657cb5707674612685ab033c6d32f2f5e089fa4b3a57cb04eccb9297b52046e6c737376e09e70614ec34101116e71b1b360b9a6655959b20ae6c4b3db77a01482e7233219014ace3153f2a0704db26f6f2505d963d79c60b0dc86236161c203345d64b4b190242dde3f3f150bf6d2ea5a521029d6df3136330708c9b31936203cf6cd3333660709ebf5d5d3e03f75c65f5f13001e6ef090912024eac11e2387099c6875151a21195e4593936200405ee15150701bbad91a275b06936af4343860396cc92369460dc86216161c206342bf4d6e37012f39215bd0700546ed0f0f1e0a956775555aa0cef72257cb57010ece5133926013b6e51d1d3a08dcc7b37a56e07626a547478e00c66e917172e003dee905360f07f9eb763634200a8ce90f2d1e0493ed14b4b320ae6c493db77a00126ef07070e00d8ce71133220d386395f5fbe00876eb1313260a32c5d3bb176002f4ed06151b05196bf3b3b7601dc7c20b636303b3abb263985) (by decide +kernel)

theorem block7296 : ∀ j : ℕ, 7296 ≤ j → j < 7296+128 → Good (8*j+7) :=
  rows_sound (a := 0x2e896e1339d10b23ea175754e01d4ce1194b32056caa32e45a1046e6cb37376e0013bf2071b0300126f307070e013b6e91d1d3a00717de0b0b6300a8ced0f2d1e00d4ae9121b3f00063f2031b0106d2fc24d4d6300876ef131326009abca0f870500d8ceb1133220dc86356161c204eccbd297b52099c68d5151a202f76d92d2d5a0c60c0941c382000d2f3070a05003ccf1091b12083ac8d359f6a00096f305050a06f96af45458a0c4fe957b7b520006cf30309060e5b6136363c60c60c0341c3820c60c0141c3820089dee2323070704db66f6f2501686e71f1f3e0cab6555d5dba0002af302030700036f3030306003f6f10d0d1a0018fea01133f06342c34d6e370001ef30303020000cf301030200006f30101020222cdd1b51360020df20f0f05083d69f4b4b960a176855353a60058ee5124f0301014e50e313f0278dda4b4b0f08dcc8137a56e08af6994d4d9a00ea6eb19193200222f115150203f93b22d9b230173e970555aa009edee21210b018cce317452e02766dd2929520f82526a5a53705196c33b3b760097eef1b1b120708c9f3193620e5b6096363c601cb6e32323460b535828d8d2f0276cd91d573a006c6ef111122097ad9a81812b02016e125254a0e5b6056363c602d0cd51f5d3e00a56ed15152a002d6f10b0b16021dee533332201eff7a1717cf05d06bb3f3f7e099cf824baf4b0024cf107150e0315bb2135f851195e4d9393620b23e9f75754e000bdf209090303dfed945452e056caa12e45a10c2165f5b5bb6089fa513a57cb00021f201030b099c68b5151a20a06ea96f6f4a0041aef0a0f2301116e91b1b360ae6c513db77a056acb52b81560b166735757ae0f82522a5a537033c6d52f2f5e014ace5153f2a05ed48d2277990249f521919e10ba0c373fbd7e00015f203030100834eb0a232d001e6f109091205ebfc23f4d69046e6c937376e07ce6a3494992007eced0d271a02e896a1339d10036bee05192307404832d6ea504eccbb297b5206f96ad45458a0675c8146bd230a9567b5555aa00546ef0f0f1e0cef72e57cb5703cf6cf3333661195e4b93936201bbadb1a275b0012cf1050f0a0779a733651bd010ece7133926013b6e71d1d3a00c66eb17172e017b5e633331100d4ae7121b3f00126f107070e) (by decide +kernel)

theorem block7424 : ∀ j : ℕ, 7424 ≤ j → j < 7424+128 → Good (8*j+7) :=
  rows_sound (a := 0x4bf0c136872d03b3ac326398500546f30f0f1e099c6915151a202a4ee53939260012cf5050f0a02568d11572390668a93324baf05736c33d3d7a033c6d92f2f5e05ed4932277990e5b6276363c600126f507070e09daa1b3e5dd90efa362638f8f00c66ef17172e058d7be398539010eceb133926013b6eb1d1d3a09bfa49a5a516002f4f306151b00876f11313260c60c2141c38200c4e0905f50a08af69d4d4d9a00d8ced11332201bbadf1a275b0171bda0d415b0cef73e57cb57003ccf3091b1200096f505050a0678cab2f8d5e0080aef0e15310006cf503090600d26df11126304f681316e74d03cf6d333336607404892d6ea502f76db2d2d5a0a176895353a6097ad9e81812b0002af502030700036f50303060675c8746bd23003f6f30d0d1a01686e91f1f3e0001ef50303020000cf501030200006f5010102056caa52e45a104eccbf297b52029c47709c6510396ccf2369460a956815555aa016c81709f3120f82532a5a53705cfd3a17cf7300746cd070e850709ec55d5d3e013dae516214d02b56dd2b2b560b535868d8d2f00ea6ed191932011f67d0b16d10021cf30a1b0501986e72121420c216655b5bb60c60c1b41c38209daa113e5dd907ce6a749499200dddee27270d0b9a66f5959b200465f2191905099cf864baf4b079ec99339966006c6f111112209daa0f3e5dd904f680516e74d01cb6e523234600e2eef212116002d6f30b0b1600a56ef15152a0a32c693bb176023a6e127274e02016e325254a0024cf307150e001cedf010e63021dee73333220628ecb57573a041d6cf35356a05196c53b3b76003cfee27270102d0cd71f5d3e083d6a14b4b960ae6c573db77a08b58b75b625b09246954f4f9e000d2ef0303320041af10a0f23102de698d8d5e00084f30116090017af306091501116eb1b1b360c60c1541c38209daa013e5dd905736c13d3d7a0402cc9256f4a0a176875353a609c9f9e5163870c4f576939331001e6f309091200195f2031b0f05cfd3617cf7308dcc8337a56e0014af30f0f0200405f215150707626ab47478e033c6d72f2f5e02a4ee33939260cab6575d5dba0242de23f3f150d8ae898181560c60c1141c38200546f10f0f1e000d2f30505120a8ed669b9b1f0b9a66d5959b20012cf3050f0a) (by decide +kernel)

theorem block7552 : ∀ j : ℕ, 7552 ≤ j → j < 7552+128 → Good (8*j+7) :=
  rows_sound (a := 0x1770e91e4b190ef160f6565ca0686a9d878712007ecf30d271a0e5b6336363c6014aceb153f2a04209ae233fa1000d2f705051200546f50f0f1e03dfedf45452e0012cf7050f0a0628ecf57573a015c9c60d278f104c76277779906f96b545458a0f8253ea5a5370ed126977aa5500126f707070e000f0f7060f0505196c93b3b760242de63f3f150e9f7626379a509daa293e5dd900c66f117172e0cef74657cb5700465f2052d190ef16056565ca010eced13392600876f31313260e5b6316363c6032cdae11995501d4ce5194b3202ab71a1b1bf30c60c2d41c38200d8cef11332200096f705050a00159f605091700054f702070905736c53d3d7a02b65e245451708dcc8937a56e05eecb52d875a005bef515150e000a1f607170104623da3f3f4b0203adf4b4b0a06306bd41418200036f70303060a32c6f3bb176012fce71e510f003f6f50d0d1a0001ef70303020000cf701030200006f70101020c4fe9b7b7b52046e6cf37376e01686eb1f1f3e0020af5061d0903cf6d533336602832e531462305cfd4217cf730668a95324baf0dc86436161c2083ac93359f6a01545ea37370b0cab65f5d5dba0647dc269692300428f30726130474cc727754e00c0fe6073f3f02783c611557700ea6ef191932009edf221210b08af69f4d4d9a03f75ce5f5f130708ca53193620e5b62d6363c601986e9212142003f0f112310309daa233e5dd90557376197daf089fa5d3a57cb006c6f311112200e3dee2d2d09018cce717452e0278dde4b4b0f002d6f50b0b16005acf30b2116027b4d3164d6300a56f115152a00627ee052d2d01cb6e723234604c26cb39397204ed5ce5d5d1f000bdf60909030dc86416161c20c60c2741c382025e6c54d7e0702016e525254a021dee933332200177f205052d03846d73131620002df60109050276cdd1d573a06f96b345458a0041af30a0f2300023f601050707cc5b275752708dcc8737a56e0002df60505010556ed35151360242dbe15319301116ed1b1b36041d6d135356a0628ecd57573a0c60c2541c382001e6f50909120c4f57a93933101944b5079a3f05196c73b3b7603dfedd45452e130ce39999966014ace9153f2a001add6030379007ecf10d271a079ec9b339966032fabf1e912d06936b7434386) (by decide +kernel)

theorem block7680 : ∀ j : ℕ, 7680 ≤ j → j < 7680+128 → Good (8*j+7) :=
  rows_sound (a := 0x6d2fca4d4d6301116f11b1b36000c6f90b120102f6ad32233770d3865b5f5fbe0a32c753bb1760d55d7299993310a851aabab390276ce11d573a007ecf50d271a0dc864d6161c20f82546a5a53703846db31316200546f70f0f1e0012cf9050f0a04c26cf3939720330cd92163421492e179f9f6a094e30237e74d083d6a94b4b9600d68db0d167500126f907070e07626b347478e0249f661919e102ab72a1b1bf303dfee145452e0678cb12f8d5e03774c71a5b750ed4e8587875a08dcc8d37a56e00c66f317172e089e5ae7b7b290e66d5e9f9f3500a8cf30f2d1e00876f51313260628ed157573a010ecef133926013b6ef1d1d3a0a06eb36f6f4a00096f905050a08af6a34d4d9a017b5ee3333110006cf90309060a956895555aa01d4ce7194b32034e9ca23872b033c6dd2f2f5e005bef715150e0dc864b6161c20d386595f5fbe0002af902030700036f90303060ef161d6565ca056caab2e45a100708d105870a003f6f70d0d1a0000cf901030200006f901010200fb9da2373050471f7a11999907f9ec36363420108be60b374d1492e0d9f9f6a0a32c733bb17602ab7261b1bf3089fa633a57cb01686ed1f1f3e05736c73d3d7a08f8ebb696946024eadb1e2d6906936bb4343860ae6c633db77a0089dee073f2302f76df2d2d5a02166d30f5f5a01eff861717cf01916010d1af71195e5f93936205d06c33f3f7e00ea6f1191932102de738d8d5e00181f60507230ba0c4f3fbd7e013cef127271a00465f61919050a1768f5353a600dddf227270d10a8506abab39006c6f51111220c60c3341c38200048f7011b02002d6f70b0b1605ebfca3f4d6902b56e12b2b5600e2ef32121160d8ae9181815600a56f315152a0b9a6775959b2043adc63787230396cd323694602ab7221b1bf3007c5ea0d0d510ef16156565ca01cb6e92323460c4fe9d7b7b520bf6d4ea5a52102766e3292952056acbd2b815602f6ad122337700762f5151e0f021deeb33332202016e725254a023a6e527274e04eccc3297b520678caf2f8d5e0b1667f5757ae05d965779c60b083ac95359f6a04c26cd393972015f9ce0f87190276cdf1d573a001e6f709091200084ef010342004bfea090951092469b4f4f9e0014af70f0f0203774c51a5b7500405f6151507) (by decide +kernel)

theorem block7808 : ∀ j : ℕ, 7808 ≤ j → j < 7808+128 → Good (8*j+7) :=
  rows_sound (a := 0x1e6fb090912021deef3333220d26c1943c98608af6a74d4d9a0014afb0f0f0202766e729295202016eb25254a00405fa15150701116f31b1b36023a6e927274e038d992154dbd0668a9d324baf099c69b5151a2001b3f6011d2d06306c341418209246a14f4f9e05ebfce3f4d6900546f90f0f1e0cab66b5d5dba00762f509321b05cfd5217cf730474ccd27754e009e7de0d0d7507ce6b149499200126fb07070e0d26c1543c9860278dc60f874b072fb0e1d91cb000e1fa031b05128221585be5f03846dd313162102de798d8d5e0a9568d5555aa01916250d1af708aa2034141ea0330cdb21634200c66f517172e099cf924baf4b02d0cdf1f5d3e00876f713132602a4eeb39392600483f60b0b3100096fb05050a01164ed0e3f35003ccf9091b12013b6f11d1d3a0ae6c693db77a072fb061d91cb0b166855757ae00d8cf311332201527b61313ab041d6d735356a0d26c0f43c986033aee73f3f2a00036fb03030603774c91a5b7501d4ce9194b320e5b6416363c60001efb030302003f6f90d0d1a00006fb0101020822fa645a145083d6ab4b4b96033c6df2f2f5e0020dfa0f0f050678cb32f8d5e00195fa0f0f0302b65e64545170a176935353a60a8ed769b9b1f0d26c0943c9860cab6695d5dba05196cd3b3b760c4fea17b7b520a32c773bb17601686ef1f1f3e0a06eb56f6f4a0c60c3d41c38201dc7ea214d210708cab3193620402cd1256f4a01275f22d2d0f09daa393e5dd9025419e1133bb009edf621210b002e2f709290600ea6f319193206f96b945458a03b3ac926398502f76e12d2d5a013cef327271a102de778d8d5e089fa673a57cb006c6f7111122083ac99359f6a002d6f90b0b1600b13ee092d3f01482e719195a01986ed21214203cf6d93333660024cf907150e000e7fa07070900a56f515152a0003ffa01090906936bd4343860222ce51b51361492e1d9f9f6a018cceb17452e02b56e32b2b5605d965d79c60b09daa373e5dd906306c14141820493edd4b4b320000ffa01010901cb6eb2323460003ffa0307030017af9060915002eef90f0f0a000d2f503033207674772685ab02766e52929520396cd523694603f75d25f5f1302016e925254a07170a742a537001e6f90909120647dc66969230101dba19a505) (by decide +kernel)

theorem block7936 : ∀ j : ℕ, 7936 ≤ j → j < 7936+128 → Good (8*j+7) :=
  rows_sound (a := 0x1356e7375a05076747f2685ab001e6fd0909120ec7f0a5dd95d0c60c4941c38201cb6ef232346089fa6f3a57cb02b56e72b2b5603cf6dd333366021def13333220e5b64b6363c60ec7f065dd95d0678cb72f8d5e03b3acd26398501116f51b1b360ec7f025dd95d02016ed25254a02766e9292952007ecf90d271a0012cfd050f0a00546fb0f0f1e0a06eb96f6f4a128222785be5f0c216795b5bb6058d74a13abab00507fa0d270b00126fd07070e000f0fd060f0506f96bd45458a0f8a6196767ce1195e6b93936204f684316e74d014acf1153f2a0dd134e4d93af0396cd92369460ef16376565ca102de7d8d8d5e05d06c93f3f7e0010efd0909060f82552a5a5370c60c4741c38200c66f717172e00627fa0f230f00876f913132600096fd05050a07404972d6ea50474ccf27754e03846df313162056cab12e45a10631fa223917d02a4eed393926010ecf3133926013b6f31d1d3a0330cdd21634202d0ce11f5d3e00d8cf511332200036fd030306017b5f23333110080af70e1531006a5fa1b1b09097adaa81812b0dc86576161c200006fd0101021492e2f9f9f6a01a5ef32d2d1e033aee93f3f2a00d89f20f233f01d4ceb194b320779a893651bd08dcc9337a56e0d386635f5fbe041d6d935356a04eccc9297b5202139ba0969870d75526afaf23056acc32b815606342cf4d6e370a8ed7a9b9b1f00222fb151502033c6e12f2f5e0628ed557573a0a32c7b3bb176038d94e153fe701686f11f1f3e01bbae71a275b0108bea0b374d0f8a60d6767ce0017afb06071b0ef16336565ca0a9568f5555aa00339f6050f370097ef91b1b1200ea6f51919320e9f76e6379a5094e32637e74d0171be20d415b013cef527271a006c6f9111122002d6fb0b0b1600708d505870a0984c8739ab720f8a6076767ce005acf90b21160024cfb07150e02f76e32d2d5a00e2ef72121160f8a6036767ce00a56f715152a0704dc26f6f250b166875757ae0d75522afaf23089e5b27b7b29000a5fa0521010ef16316565ca074e5b669872303b3acb263985090b4432a93bd018cced17452e03cf6db3333660d386615f5fbe002eefb0f0f0a0708cad31936202b56e52b2b5602c37ea31313f01cb6ed232346063ab5e1b87bd01d9dee39391307cc5ba757527) (by decide +kernel)

theorem block8064 : ∀ j : ℕ, 8064 ≤ j → j < 8064+128 → Good (8*j+7) :=
  rows_sound (a := 0x7674832685ab02568dd1572391492e3d9f9f6a001e6ff09091208af6ad4d4d9a03774cf1a5b75018ccf117452e0dc865f6161c20e66d6e9f9f3507ce6b7494992005e8f7063f150d26c3343c98605cfd5e17cf7301cb6f123234601d9df239391302541a61133bb05196d33b3b76000d2ff0505120402cd7256f4a01116f71b1b360012cff050f0a0e5b6516363c600546fd0f0f1e00834f90a232d158181b8f9a8f02016ef25254a0d8ae9d81815600126ff07070e02766eb2929520013bfe071b03023a6ed27274e099c6a15151a20493ee34b4b320020dfe071909044fdde57571d0242dca153193083aca1359f6a046e6d937376e03b3acf263985014acf3153f2a07626bb47478e09daa4b3e5dd9000d2ff070a050013bfe030f150cef75e57cb5700096ff05050a00876fb1313260471fd63377330006cff030906003ccfd091b120276ce71d573a08aa2bd5b82410cab6735d5dba0396cdb2369460dc865d6161c210a853aabab39005befd15150e00036ff030306013b6f51d1d3a089e5b67b7b2900d8cf711332206f96bf45458a0000cff01030200006ff010102003f6fd0d0d1a07674812685ab02f6ad922337707cc5be7575270020dfe0f0f0502d0ce31f5d3e0330cdf2163420020afd061d0906936c343438606306c74141820708cb1319362001fbfe090d0d0ef163d6565ca01d4ced194b32089fa713a57cb15818118f9a8f00222fd1515020a8ed7e9b9b1f0f8a6236767ce0d26c2d43c98604c26d5393972032f1863fcf090987fba5b5b75056cab32e45a105eecbf2d875a0709ed15d5d3e01686f31f1f3e0984c8b39ab72009edfa21210b01275f62d2d0f033c6e32f2f5e0c60c4b41c38201bbae91a275b00ea6f719193201dc7ee214d210a176995353a6002d6fd0b0b16013cef727271a0a61da287872d0ec7f125dd95d0d8ae9b8181560024cfd07150e0b9a6835959b20003ffe01090909246a54f4f9e0cab6715d5dba145bf068585ab00a56f915152a00b13f2092d3f00c0fee073f3f013daef16214d01986f1212142083ac9f359f6a0000ffe01010902f76e52d2d5a0003ffe030703024eae11e2d6905196d13b3b76002eefd0f0f0a08dcc9537a56e002d8fd0d0e0d0402cd5256f4a018ccef17452e0779a8b3651bd) (by decide +kernel)

theorem all_blocks : ∀ j : ℕ, 0 ≤ j → j < 8192 → Good (8*j+7) :=
  (append_blocks (append_blocks (append_blocks (append_blocks (append_blocks (append_blocks block0 block128) (append_blocks block256 block384)) (append_blocks (append_blocks block512 block640) (append_blocks block768 block896))) (append_blocks (append_blocks (append_blocks block1024 block1152) (append_blocks block1280 block1408)) (append_blocks (append_blocks block1536 block1664) (append_blocks block1792 block1920)))) (append_blocks (append_blocks (append_blocks (append_blocks block2048 block2176) (append_blocks block2304 block2432)) (append_blocks (append_blocks block2560 block2688) (append_blocks block2816 block2944))) (append_blocks (append_blocks (append_blocks block3072 block3200) (append_blocks block3328 block3456)) (append_blocks (append_blocks block3584 block3712) (append_blocks block3840 block3968))))) (append_blocks (append_blocks (append_blocks (append_blocks (append_blocks block4096 block4224) (append_blocks block4352 block4480)) (append_blocks (append_blocks block4608 block4736) (append_blocks block4864 block4992))) (append_blocks (append_blocks (append_blocks block5120 block5248) (append_blocks block5376 block5504)) (append_blocks (append_blocks block5632 block5760) (append_blocks block5888 block6016)))) (append_blocks (append_blocks (append_blocks (append_blocks block6144 block6272) (append_blocks block6400 block6528)) (append_blocks (append_blocks block6656 block6784) (append_blocks block6912 block7040))) (append_blocks (append_blocks (append_blocks block7168 block7296) (append_blocks block7424 block7552)) (append_blocks (append_blocks block7680 block7808) (append_blocks block7936 block8064))))))

theorem seven_small {m : ℕ} (hm : m ≤ 65536) (h7 : m%8=7) : Good m := by
  have := all_blocks (m/8) (by omega) (by omega)
  rwa [show 8*(m/8)+7=m by omega] at this

theorem small_squarefree_part {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hs : Squarefree m)
    (h : m ≤ 65536) : Good (k^2*m) := by
  apply Good.scale _ hk
  by_cases h7 : m%8=7
  · exact seven_small h h7
  · exact nonexceptional hm hs h7

theorem through_65536 {n : ℕ} (hn : 0 < n) (h : n ≤ 65536) : Good n := by
  obtain ⟨m,k,hm,hk,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hle := Nat.le_mul_of_pos_left m (show 0 < k^2 by positivity)
  rw [← he]
  exact small_squarefree_part hk hm hs (by omega)

theorem remaining_iff :
    (∀ n : ℕ, 0 < n → Good n) ↔
      ∀ m : ℕ, 65536 < m → Squarefree m → m%8 = 7 → ¬EasyNorm m → DivisorCover m := by
  rw [reduction]
  constructor
  · exact fun h m _ => h m
  intro h m hs h7 he
  rcases le_or_gt m 65536 with hm|hm
  · exact (divisor_criterion h7).mp (seven_small hm h7)
  exact h m hm hs h7 he

end FourSquares13

namespace FourSquares13

lemma descent_gap :
    IsSquare ((9+3*7+13*7)*9*7*7 : ℕ) ∧
    2^2*255 = (29^2+179 : ℕ) ∧ 3^2*255 = (46^2+179 : ℕ) ∧
    (¬∃ w v : ℕ, 255 = w^2 + 179*v^2) ∧ Good 255 := by
  refine ⟨⟨231,rfl⟩,rfl,rfl,?_,9,7,2,11,by decide,by decide,rfl,84,rfl⟩
  rintro ⟨w,v,h⟩
  have hv : v ≤ 1 := by nlinarith
  have hw : w ≤ 15 := by nlinarith
  interval_cases v <;> interval_cases w <;> norm_num at h

end FourSquares13
namespace FourSquares13

lemma simple_root {a b c d e f g h : ℕ} (ha : 0 < a)
    (hs : ∀ t : ℕ, IsSquare ((a*t+b)*((c*t+d)*(e*t+f)*(g*t+h)))) :
    a*d = c*b ∨ a*f = e*b ∨ a*h = g*b := by
  by_contra! bad
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (a+a*d+c*b+a*f+e*b+a*h+g*b+1)
  have : Fact p.Prime := ⟨hpr⟩
  have hap : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt ha (by omega)
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne,ZMod.natCast_eq_zero_iff]
  let t := (-(b : ZMod p) / a).val
  have ht : p ∣ a*t+b := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [t,mul_div_cancel₀ _ ha0]
  have avoid {s u v : ℕ} (hsu : p ∣ a*s+b)
      (hv : a*v < p) (hu : u*b < p) (hne : a*v ≠ u*b) :
      Nat.Coprime p (u*s+v) := by
    rw [hpr.coprime_iff_not_dvd]
    intro hd
    apply hne
    apply Nat.ModEq.eq_of_lt_of_lt _ hv hu
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [← ZMod.natCast_eq_zero_iff] at hsu hd
    push_cast at *
    linear_combination (a : ZMod p)*hd - (u : ZMod p)*hsu
  have hit (s : ℕ) (hsu : p ∣ a*s+b) : p^2 ∣ a*s+b := by
    have hc := avoid hsu (by omega) (by omega) bad.1
    have he := avoid hsu (by omega) (by omega) bad.2.1
    have hg := avoid hsu (by omega) (by omega) bad.2.2
    obtain ⟨r,hr⟩ := hs s
    have hpr' : p ∣ r := hpr.dvd_of_dvd_pow (n:=2)
      (by rw [sq, ← hr]; exact hsu.mul_right _)
    apply (((hc.mul_right he).mul_right hg).pow_left 2).dvd_of_dvd_mul_right
    rw [hr, ← sq]
    exact pow_dvd_pow_of_dvd hpr' _
  have hs' := hit (t+p) (by rw [show a*(t+p)+b = a*t+b+p*a by ring]
                            exact dvd_add ht (dvd_mul_right p a))
  rw [show a*(t+p)+b = a*t+b+p*a by ring] at hs'
  have hd := (Nat.dvd_add_iff_right (hit t ht)).mpr hs'
  rw [sq] at hd
  exact hap (Nat.dvd_of_mul_dvd_mul_left hpr.pos hd)

lemma affine_pair {a b c d e f i j k : ℕ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (hi : 0 < i) (hj : 0 < j)
    (hs : ∀ t : ℕ, IsSquare ((a*t+b)*(c*t+d)*(e*t+f)*
      ((i*a+j*c+k*e)*t+(i*b+j*d+k*f)))) :
    a*d = c*b := by
  have hX := simple_root (b:=b) (c:=c) (d:=d) (e:=e) (f:=f)
    (g:=i*a+j*c+k*e) (h:=i*b+j*d+k*f) ha (fun t => by
      simpa only [mul_assoc] using hs t)
  have hY := simple_root (b:=d) (c:=a) (d:=b) (e:=e) (f:=f)
    (g:=i*a+j*c+k*e) (h:=i*b+j*d+k*f) hc (fun t => by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hs t)
  rcases hX with h|h|h
  · exact h
  · rcases hY with g|g|g
    · exact g.symm
    · apply Nat.eq_of_mul_eq_mul_left he
      linear_combination c*h - a*g
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < i*a + k*e by positivity)
      linear_combination c*k*h - a*g
  · rcases hY with g|g|g
    · exact g.symm
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < j*c+k*e by positivity)
      linear_combination c*h - a*k*g
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < i*a+j*c+k*e by positivity)
      linear_combination c*h - a*g

theorem affine_rigidity {a b c d e f : ℕ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (hs : ∀ t : ℕ, IsSquare (((a*t+b)+3*(c*t+d)+13*(e*t+f))*
      (a*t+b)*(c*t+d)*(e*t+f))) :
    a*d = c*b ∧ a*f = e*b := by
  constructor
  · apply affine_pair (e:=e) (f:=f) (k:=13) ha hc he
      (by decide : 0 < 1) (by decide : 0 < 3)
    intro t
    convert hs t using 1
    ring
  · apply affine_pair (e:=c) (f:=d) (k:=3) ha he hc
      (by decide : 0 < 1) (by decide : 0 < 13)
    intro t
    convert hs t using 1
    ring


lemma normalize_ray {a c e x y z : ℕ} (ha : 0 < a)
    (h1 : a*y=c*x) (h2 : a*z=e*x) :
    ∃ D v : ℕ, D ≤ a^2+c^2+e^2 ∧ x^2+y^2+z^2 = D*v^2 := by
  obtain ⟨g,r,v,hg,hc,hra,hvx⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left x ha)
  have hr : 0 < r := Nat.pos_of_ne_zero (fun he => by simp [he] at hra; omega)
  have h1' : r*y=c*v := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [hra,hvx] at h1
    linear_combination h1
  have h2' : r*z=e*v := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [hra,hvx] at h2
    linear_combination h2
  obtain ⟨C,hC⟩ := hc.dvd_of_dvd_mul_right (show r ∣ c*v from ⟨y,h1'.symm⟩)
  obtain ⟨E,hE⟩ := hc.dvd_of_dvd_mul_right (show r ∣ e*v from ⟨z,h2'.symm⟩)
  rw [hC,mul_assoc] at h1'
  rw [hE,mul_assoc] at h2'
  have hy := Nat.eq_of_mul_eq_mul_left hr h1'
  have hz := Nat.eq_of_mul_eq_mul_left hr h2'
  refine ⟨g^2+C^2+E^2,v,?_,by rw [hvx,hy,hz]; ring⟩
  rw [hra,hC,hE]
  have bound (b : ℕ) : b^2 ≤ (r*b)^2 :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hr) _
  exact Nat.add_le_add (Nat.add_le_add (bound g) (bound C)) (bound E)

end FourSquares13

namespace FourSquares13

theorem no_bounded_lines (K N : ℕ) : ∃ p > N, p.Prime ∧ p%8=7 ∧
    ∀ a b c d e f : ℕ, 0 < a → 0 < c → 0 < e → a^2+c^2+e^2 ≤ K →
      (∀ t : ℕ, IsSquare (((a*t+b)+3*(c*t+d)+13*(e*t+f))*(a*t+b)*(c*t+d)*(e*t+f))) →
      ∀ t w : ℕ, p ≠ (a*t+b)^2 + (c*t+d)^2 + (e*t+f)^2 + w^2 := by
  obtain ⟨p,hp,hpr,h7,hlarge⟩ := prime_obstruction K N
  refine ⟨p,hp,hpr,h7,?_⟩
  intro a b c d e f ha hc he hb hs t w hn
  obtain ⟨h1,h2⟩ := affine_rigidity ha hc he hs
  obtain ⟨D,v,hd,hv⟩ := normalize_ray (x:=a*t+b) (y:=c*t+d) (z:=e*t+f) (c:=c) (e:=e)
    ha (by linear_combination h1) (by linear_combination h2)
  rw [hv,add_comm] at hn
  obtain ⟨q,_,hq,_,hdvd,_⟩ := hlarge w D v hn
  have hd0 : D ≠ 0 := by
    intro h
    exact not_three h7 w 0 0 (by simpa [h] using hn)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd
  omega

end FourSquares13

namespace FourSquares13
open Finset Filter

lemma sparse_primes {C : ℕ} (hc : 0 < C) :
    ∃ X : ℕ, 4 ≤ X ∧ 4 * (C*X).primeCounting < X := by
  have ht : Tendsto (fun X : ℕ => ((C*X : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f:=id)
      (fun n => Nat.le_mul_of_pos_left n hc) tendsto_id)
  have hb := ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have hl := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_gt_atTop (4*(Real.log 4 + 1)*C))
  obtain ⟨X,hX,hb',hl'⟩ := ((eventually_ge_atTop 4).and (hb.and hl)).exists
  refine ⟨X,hX,?_⟩
  simp only [Function.comp_apply, Nat.floor_natCast] at hb' hl'
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hpos : 0 < Real.log ((C*X:ℕ):ℝ) := Real.log_pos
    (by exact_mod_cast (show 1 < C*X by nlinarith))
  have hlt : 4 * (((C*X).primeCounting : ℕ) : ℝ) < X := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 4))
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    rw [Nat.cast_mul] at hl' ⊢
    nlinarith only [mul_lt_mul_of_pos_right hl' hx]
  exact_mod_cast hlt

lemma sum_invsq {s : Finset ℕ} {B : ℕ} (hb : 4 ≤ B)
    (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ B) :
    ∑ p ∈ s, (1:ℝ) / (p:ℝ)^2 ≤ 1/4 := by
  let f := fun p : ℕ => (-1:ℝ) / ((p:ℝ)-1)
  calc
    _ ≤ ∑ p ∈ s, (f (p+1) - f p) := by
      apply sum_le_sum
      intro p hp
      have h : (5:ℝ) ≤ p := by exact_mod_cast (hs p hp).1
      have h0 : (0:ℝ) < p := by linarith
      have h1 : (0:ℝ) < p-1 := by linarith
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      linarith
    _ ≤ ∑ p ∈ Ico 5 (B+1), (f (p+1) - f p) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun p hp => mem_Ico.mpr ⟨(hs p hp).1, by have := (hs p hp).2; omega⟩
      intro p hp _
      have h : (5:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
      have h0 : (0:ℝ) < p := by linarith
      have h1 : (0:ℝ) < p-1 := by linarith
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_Ico_sub f (by omega)]
      norm_num [f]
      have h0 : (0:ℝ) < B := by exact_mod_cast (show 0<B by omega)
      field_simp
      linarith

def bad (A B D X p : ℕ) : Finset ℕ :=
  (range X).filter (fun t => p^2 ∣ (A*t+B)^2 + D)

lemma small_image {p D : ℕ} [Fact p.Prime] (s : Finset ℕ) (f : ℕ → ZMod p)
    (h : ∀ t ∈ s, (f t)^2 + D = 0) : (s.image f).card ≤ 2 := by
  rcases s.eq_empty_or_nonempty with rfl|⟨t,ht⟩
  · simp
  have sub : s.image f ⊆ {f t, -(f t)} := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
    have he : (f u)^2 = (f t)^2 := add_right_cancel ((h u hu).trans (h t ht).symm)
    simpa only [mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp he
  apply le_trans (card_le_card sub)
  exact card_le_two

lemma same_root {x y p D : ℕ} (hp : p.Prime) (hp2 : 2<p) (hD : ¬p ∣ D)
    (hx : p^2 ∣ x^2 + D) (hy : p^2 ∣ y^2 + D) (h : x ≡ y [MOD p]) :
    x ≡ y [MOD p^2] := by
  have hpx : ¬p ∣ x := by
    intro h'
    exact hD ((Nat.dvd_add_iff_right (dvd_pow h' (by decide : 2 ≠ 0))).mpr
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hx))
  have hcop : Nat.Coprime p (x+y) := by
    rw [hp.coprime_iff_not_dvd]
    intro h'
    have hd := ((h.symm.add_left x).dvd_iff (dvd_refl p)).mp h'
    rw [← two_mul, hp.dvd_mul] at hd
    exact hd.elim (Nat.not_dvd_of_pos_of_lt (by decide) hp2) hpx
  have he := ((Nat.modEq_zero_iff_dvd.mpr hx).trans
    (Nat.modEq_zero_iff_dvd.mpr hy).symm).add_right_cancel' D
  apply Nat.ModEq.cancel_left_of_coprime (hcop.pow_left 2)
  convert he.add_right (x*y) using 1 <;> ring

theorem bad_bound {A B D X p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬p ∣ A) (hd : ¬p ∣ D) :
    (bad A B D X p).card ≤ (X / p^2+1)*2 := by
  have : Fact p.Prime := ⟨hp⟩
  let f := fun t : ℕ => ((A*t+B:ℕ) : ZMod p)
  let s := bad A B D X p
  have hs : ∀ t ∈ s, t < X ∧ p^2 ∣ (A*t+B)^2+D := by
    simp [s,bad]
  have hi : (s.image f).card ≤ 2 := by
    apply small_image (D:=D)
    intro t ht
    have hh := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (hs t ht).2
    simpa only [f,Nat.cast_add,Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hh
  have hc : s.card ≤ ((range (X/p^2+1)) ×ˢ (s.image f)).card := by
    apply card_le_card_of_injOn (fun t => (t/p^2, f t))
    · intro t ht
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (hs t ht).1.le)), mem_image_of_mem _ ht⟩
    intro t ht u hu heq
    obtain ⟨hdv,hfu⟩ := Prod.mk.inj heq
    have hm := same_root hp hp2 hd (hs t ht).2 (hs u hu).2
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hfu)
    have hmod := Nat.ModEq.cancel_left_of_coprime
      ((hp.coprime_iff_not_dvd.mpr ha).pow_left 2) (hm.add_right_cancel' B)
    have h1 := Nat.div_add_mod t (p^2)
    rw [hdv, show t%(p^2) = u%(p^2) from hmod, Nat.div_add_mod] at h1
    exact h1.symm
  rw [card_product,card_range] at hc
  exact hc.trans (Nat.mul_le_mul_left _ hi)

lemma sieve_card {A B D X Y : ℕ} (hY : 4 ≤ Y) (hX : 4 * Y.primeCounting < X)
    (s : Finset ℕ) (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ Y ∧ p.Prime ∧ ¬p ∣ A ∧ ¬p ∣ D) :
    (s.biUnion (bad A B D X)).card < X := by
  have h₁ : s.card ≤ Y.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (fun p hp => Nat.mem_primesLE.mpr ⟨(hs p hp).2.1,(hs p hp).2.2.1⟩)
  have h₂ : 4 * (s.card : ℝ) < X := by exact_mod_cast (show 4*s.card<X by omega)
  have h₃ := sum_invsq (s:=s) hY (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
  suffices ((s.biUnion (bad A B D X)).card : ℝ) < X by exact_mod_cast this
  calc
    _ ≤ ((∑ p ∈ s, (bad A B D X p).card : ℕ) : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ s, (((X:ℝ)*(1/(p:ℝ)^2)+1)*2) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hp5,-,hpr,ha,hd⟩ := hs p hp
      have h4 := bad_bound (B:=B) (X:=X) hpr (by omega) ha hd
      apply le_trans (Nat.cast_le.mpr h4)
      push_cast
      rw [← mul_div_assoc, mul_one]
      gcongr
      rw [← Nat.cast_pow]
      exact Nat.cast_div_le
    _ = ((X:ℝ)*(∑ p ∈ s, 1/(p:ℝ)^2)+s.card)*2 := by
      rw [← sum_mul,sum_add_distrib,← mul_sum]
      simp
    _ < _ := by nlinarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) X)]

theorem sieve {A B D : ℕ} (ha : 0 < A) (hd : 0 < D)
    (hgood : ∀ t p : ℕ, p.Prime → p^2 ∣ (A*t+B)^2+D → 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D) :
    ∃ t : ℕ, Squarefree ((A*t+B)^2+D) := by
  let C := A+B+D+1
  have hc : 0<C := by unfold C; omega
  obtain ⟨X,hX,hcnt⟩ := sparse_primes hc
  let s := (C*X).primesLE.filter (fun p => 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D)
  have h : (s.biUnion (bad A B D X)).card < X := by
    apply sieve_card (by nlinarith : 4 ≤ C*X) hcnt
    intro p hp
    obtain ⟨hp,h5,hpA,hpD⟩ := mem_filter.mp hp
    exact ⟨h5,(Nat.mem_primesLE.mp hp).1,(Nat.mem_primesLE.mp hp).2,hpA,hpD⟩
  by_contra! hbad
  apply h.not_ge
  conv_lhs => rw [← card_range X]
  apply card_le_card
  intro t ht
  have ht' := mem_range.mp ht
  have hb := hbad t
  rw [Nat.squarefree_iff_prime_squarefree] at hb
  push Not at hb
  obtain ⟨p,hp,hp'⟩ := hb
  rw [← sq] at hp'
  have hle : p ≤ C*X := by
    have h₁ : A*t+B+D ≤ C*X := by unfold C; nlinarith
    have h₂ := Nat.le_of_dvd (by positivity) hp'
    by_contra! hg
    have h₃ := Nat.pow_lt_pow_left (h₁.trans_lt hg) (by decide : 2 ≠ 0)
    nlinarith [mul_nonneg (Nat.zero_le (A*t+B)) (Nat.zero_le D)]
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle,hp⟩,
    hgood t p hp hp'⟩,mem_filter.mpr ⟨ht,hp'⟩⟩

lemma remove_primes {M D : ℕ} (hd : 0 < D) :
    ∃ P : ℕ, 0 < P ∧ Nat.Coprime M P ∧ P ∣ D ∧
      ∀ p : ℕ, p.Prime → ¬p ∣ M → p ∣ D → p ∣ P := by
  let s := D.primeFactors.filter (fun p => ¬p ∣ M)
  have h : (∏ p ∈ s, p) ∣ D := (Finset.prod_dvd_prod_of_subset s D.primeFactors (fun p => p) (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd D)
  refine ⟨_, Nat.pos_of_dvd_of_pos h hd, ?_, h, ?_⟩
  · rw [Nat.coprime_prod_right_iff]
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors hp1).coprime_iff_not_dvd.mpr hp2).symm
  · intro p hp hm hpd
    exact dvd_prod_of_mem (fun p => p)
      (show p ∈ s from mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩,hm⟩)

lemma squarefree_shift {n M D w : ℕ} (hs : Squarefree n) (hm : 0 < M) (hm6 : 6 ∣ M)
    (hd : 0 < D) (h : n ≡ w^2+D [MOD M^2]) (N : ℕ) :
    ∃ W : ℕ, N < W ∧ W ≡ w [MOD M^2] ∧ Squarefree (W^2+D) := by
  obtain ⟨P,hp,hcop,hpd,hpr⟩ := remove_primes (M:=M) hd
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder (hcop.pow_left 2) w 1
  let A := M^2*P
  let B := A*(N+1)+b
  have ha : 0 < A := by unfold A; positivity
  have congrB (t : ℕ) : A*t+B ≡ b [MOD A] := by
    exact Nat.ModEq.modulus_mul_add.trans Nat.ModEq.modulus_mul_add
  have congrM (t : ℕ) : A*t+B ≡ w [MOD M^2] :=
    ((congrB t).of_dvd (dvd_mul_right _ _)).trans hb
  have congrP (t : ℕ) : A*t+B ≡ 1 [MOD P] :=
    ((congrB t).of_dvd (dvd_mul_left _ _)).trans hb'
  have hgood : ∀ t p : ℕ, p.Prime → p^2 ∣ (A*t+B)^2+D → 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D := by
    intro t p hq hv
    have hpm : ¬p ∣ M := by
      intro hpm
      have e := (((congrM t).pow 2).add_right D).trans h.symm
      have hh := (e.dvd_iff (pow_dvd_pow_of_dvd hpm 2)).mp hv
      exact Nat.squarefree_iff_prime_squarefree.mp hs p hq (by rwa [← sq])
    have hpn : ¬p ∣ D := by
      intro hpn
      have hh := ((congrP t).dvd_iff (hpr p hq hpm hpn)).mp
      apply hq.not_dvd_one
      apply hh
      apply hq.dvd_of_dvd_pow (n:=2)
      exact (Nat.dvd_add_iff_left hpn).mpr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hv)
    refine ⟨?_, ?_, hpn⟩
    · by_contra! hlt
      have hh : p ∣ 6 := by
        have h2 := hq.two_le
        interval_cases p <;> first | decide | contradiction
      exact hpm (hh.trans hm6)
    · intro e
      exact (hq.dvd_mul.mp e).elim (fun e' => hpm (hq.dvd_of_dvd_pow e'))
        (fun e' => hpn (e'.trans hpd))
  obtain ⟨t,ht⟩ := sieve ha hd hgood
  exact ⟨_, by unfold B; nlinarith, congrM t, ht⟩


theorem squarefree_progression {n : ℕ} (hs : Squarefree n) (h7 : n%8=7)
    {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ k > N, Squarefree k ∧ k%8=7 ∧ k ≡ n [MOD m] ∧ Good k ∧
      ∃ x y w a : ℕ, 0 < x ∧ 0 < y ∧ k = x^2+y^2+y^2+w^2 ∧ x*y*y = (x+16*y)*a^2 := by
  let M := 24*m
  have hM : 0 < M := by unfold M; positivity
  have h6 : 6 ∣ M := (by decide : 6 ∣ 24).trans (dvd_mul_right _ m)
  have h8 : 8 ∣ M^2 := ((by decide : 8 ∣ 24).trans (dvd_mul_right _ m)).trans
    (dvd_pow_self M (by decide : 2 ≠ 0))
  have hm' : m ∣ M^2 := (dvd_mul_left _ _).trans (dvd_pow_self M (by decide : 2 ≠ 0))
  obtain ⟨x,y,w,hx,hy,_,he,a,ha⟩ :=
    integral_ratio_congruence h7 (M^2) (by positivity)
  let D := x^2+y^2+y^2
  have hd : 0 < D := by unfold D; positivity
  have hw : n ≡ w^2+D [MOD M^2] := by rw [add_comm]; exact he
  obtain ⟨W,hW,hW',hsf⟩ := squarefree_shift hs hM h6 hd hw N
  have e := ((hW'.pow 2).add_right D).trans hw.symm
  have e' : W^2+D = x^2+y^2+y^2+W^2 := add_comm _ _
  refine ⟨W^2+D, by nlinarith, hsf, (show (W^2+D)%8 = n%8 from e.of_dvd h8).trans h7,
    e.of_dvd hm', ⟨x,y,y,W,hx,le_rfl,e',(x+3*y+13*y)*a,?_⟩,
    x,y,W,a,hx,hy,e',?_⟩
  · linear_combination (x+3*y+13*y)*ha
  · linear_combination ha

theorem large_squarefree_solutions (K N : ℕ) :
    ∃ k > N, Squarefree k ∧ k%8=7 ∧ NeedsLarge K k ∧ Good k := by
  let m := 8 * K.factorial
  have hm : 0 < m := by unfold m; positivity
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨p,_,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod (isUnit_one.neg :
    IsUnit (-1 : ZMod m)) N
  have hp1 : m ∣ p+1 := by rw [← ZMod.natCast_eq_zero_iff]; simp [he]
  have h7 := (progression hp1).1
  obtain ⟨k,hk,hks,hk7,hmod,hg,-⟩ :=
    squarefree_progression hp.squarefree h7 hm N
  exact ⟨k,hk,hks,hk7,(progression (((hmod.add_right 1).dvd_iff (dvd_refl m)).mpr hp1)).2,hg⟩

end FourSquares13

namespace FourSquares13

lemma small_prime_square {p K : ℕ} [hp : Fact p.Prime] (h7 : p % 8 = 7)
    (hk : K.factorial ∣ p+1) {q : ℕ} (hq : q.Prime) (h : q ≤ K) :
    IsSquare (q : ZMod p) := by
  have : Fact q.Prime := ⟨hq⟩
  have hneg : (p : ZMod q) = -1 := by
    have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.dvd_factorial hq.pos h).trans hk)
    simpa [eq_neg_iff_add_eq_zero] using h1
  rcases hq.eq_two_or_odd with rfl | ho
  · simpa using (ZMod.exists_sq_eq_two_iff (show p ≠ 2 by omega)).mpr (Or.inr h7)
  by_cases hq1 : q % 4 = 1
  · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq1 (show p ≠ 2 by omega),
      hneg, ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hne : p ≠ q := by
    rintro rfl
    simp at hneg
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (show p%4=3 by omega)
    (show q%4=3 by omega) hne, hneg, ZMod.exists_sq_eq_neg_one_iff]
  omega

def Smooth (K D : ℕ) := ∀ q : ℕ, q.Prime → q ∣ D → q ≤ K

lemma smooth_square {p K : ℕ} [hp : Fact p.Prime] (h7 : p%8=7)
    (hk : K.factorial ∣ p+1) (D : ℕ) (h : Smooth K D) :
    IsSquare (D : ZMod p) := by
  induction D using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq => exact small_prime_square h7 hk hq (h q hq (dvd_refl q))
  | mul a b iha ihb =>
    rw [Nat.cast_mul]
    exact (iha (fun q hq hd => h q hq (hd.mul_right b))).mul
      (ihb (fun q hq hd => h q hq (hd.mul_left a)))

lemma excludes_smooth {p K n : ℕ} [hp : Fact p.Prime] (h7 : p%8=7)
    (hk : K.factorial ∣ p+1) (hpk : K < p) (hn : Squarefree n) (hd : p ∣ n)
    {w D v : ℕ} (he : n = w^2 + D*v^2) : ¬Smooth K D := by
  intro hs
  have hD : (D:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact fun h => hpk.not_ge (hs p hp.out h)
  have hz : (w : ZMod p)^2 + D*(v : ZMod p)^2 = 0 := by
    rw [he] at hd
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  obtain ⟨r,hr⟩ := smooth_square h7 hk D hs
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr; exact hD hr
  have hv : (v:ZMod p) = 0 := by
    by_contra h
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (w : ZMod p) / (r*(v:ZMod p))) _ (by omega)
    rw [hr] at hz
    field_simp
    linear_combination hz
  have hw : (w:ZMod p) = 0 := by simpa [hv] using hz
  rw [ZMod.natCast_eq_zero_iff] at hw hv
  apply Nat.squarefree_iff_prime_squarefree.mp hn p hp.out
  rw [he,← sq]
  exact dvd_add (pow_dvd_pow_of_dvd hw _) ((pow_dvd_pow_of_dvd hv _).mul_left _)

lemma minus_primes {n m : ℕ} (hs : Squarefree n) (h7 : n%8=7) (hm : 0 < m) (K : ℕ) :
    ∃ p u : ℕ, p.Prime ∧ K < p ∧ p%8=7 ∧ K.factorial ∣ p+1 ∧
      Squarefree u ∧ u%8=7 ∧ u ≡ n [MOD m] ∧ p ∣ u := by
  let L := 8*m*K.factorial
  have hL : 0 < L := by unfold L; positivity
  have : NeZero L := ⟨hL.ne'⟩
  have h8 : 8 ∣ L := (dvd_mul_right _ _).mul_right _
  have hM : m ∣ L := (dvd_mul_left _ _).mul_right _
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (isUnit_one.neg : IsUnit (-1 : ZMod L)) (n+K)
  obtain ⟨r,hr,hrr,he'⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (isUnit_one.neg : IsUnit (-1 : ZMod L)) (n*p)
  have hpn : 0 < n := by omega
  have hp' : L ∣ p+1 := by rw [← ZMod.natCast_eq_zero_iff]; simp [he]
  have heq : n*p*r ≡ n [MOD L] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [he,he']
  have hnp : Squarefree (n*p) := (Nat.squarefree_mul
    (hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpn (by omega))).symm).mpr
      ⟨hs,hpr.squarefree⟩
  have hnp' : Squarefree (n*p*r) := (Nat.squarefree_mul
    (hrr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hpn hpr.pos) hr)).symm).mpr
      ⟨hnp,hrr.squarefree⟩
  exact ⟨p,n*p*r,hpr,by omega,by have := h8.trans hp'; omega,
    dvd_trans (dvd_mul_left _ _) hp',hnp', (show (n*p*r)%8=n%8 from heq.of_dvd h8).trans h7,
    heq.of_dvd hM, (dvd_mul_left p n).mul_right _⟩

theorem dense_escaping {n : ℕ} (hs : Squarefree n) (h7 : n%8=7)
    {m : ℕ} (hm : 0 < m) (K N : ℕ) :
    ∃ k > N, Squarefree k ∧ k%8=7 ∧ k ≡ n [MOD m] ∧ Good k ∧
      ∀ w D v : ℕ, k = w^2 + D*v^2 → ¬Smooth K D := by
  obtain ⟨p,u,hpr,hp,hp7,hfac,hu,hu7,he,hpu⟩ := minus_primes hs h7 hm K
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨k,hk,hks,hk7,hku,hg,-⟩ :=
    squarefree_progression hu hu7 (Nat.mul_pos hm hpr.pos) N
  have hpk := (hku.dvd_iff (dvd_mul_left p m)).mpr hpu
  exact ⟨k,hk,hks,hk7,(hku.of_dvd (dvd_mul_right m p)).trans he,hg,
    fun _ _ _ h => excludes_smooth hp7 hfac hp hks hpk h⟩

end FourSquares13

namespace FourSquares13

/-- The ordered four-square question in Conjecture 4.13(ii) of
Z.-W. Sun, Refining Lagrange's four-square theorem, J. Number Theory
175 (2017), 167–190, https://arxiv.org/pdf/1604.06723#page=22. -/
def Sun413ii : Prop :=
  ∀ n : ℤ, 0 < n → ∃ x y z w r : ℤ, 0 < x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w ∧
    y ≥ z ∧ n = x^2+y^2+z^2+w^2 ∧ x*y*z*(x+3*y+13*z) = r^2

theorem sun_equivalence : (∀ n : ℕ, 0 < n → Good n) ↔ Sun413ii := by
  constructor
  · intro h n hn
    lift n to ℕ using hn.le
    obtain ⟨x,y,z,w,hx,hzy,he,r,hr⟩ := h n (by omega)
    refine ⟨x,y,z,w,r,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
    · exact_mod_cast he
    · have e : x*y*z*(x+3*y+13*z) = r^2 := by rw [sq,← hr]; ring
      exact_mod_cast e
  · intro h n hn
    obtain ⟨x,y,z,w,r,hx,hy,hz,hw,hzy,he,hr⟩ := h n (by omega)
    lift x to ℕ using hx.le
    lift y to ℕ using hy
    lift z to ℕ using hz
    lift w to ℕ using hw
    refine ⟨x,y,z,w,by omega,by omega,?_,r.natAbs,?_⟩
    · exact_mod_cast he
    · rw [← sq]
      zify
      rw [sq_abs,← hr]
      ring

end FourSquares13

namespace FourSquares13

theorem dense_residual {n : ℕ} (hs : Squarefree n) (h7 : n%8=7)
    {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ k > N, 65536 < k ∧ Squarefree k ∧ k%8=7 ∧ k ≡ n [MOD m] ∧
      ¬EasyNorm k ∧ DivisorCover k := by
  obtain ⟨k,hk,hks,hk7,he,hg,hb⟩ := dense_escaping hs h7 hm 22 (N+65536)
  refine ⟨k,by omega,by omega,hks,hk7,he,?_,(divisor_criterion hk7).mp hg⟩
  have hex : ∀ D : ℕ, 0 < D → D ≤ 22 → (∃ x y : ℤ, (k:ℤ)=x^2+D*y^2) → False := by
    rintro D hd hd' ⟨x,y,h⟩
    have hxy : k = x.natAbs^2 + D*y.natAbs^2 := by
      zify
      simpa only [sq_abs] using h
    exact hb _ _ _ hxy (fun q _ hq => (Nat.le_of_dvd hd hq).trans hd')
  rintro (h6|h22|⟨h14,a,b,hab,ha,hb'⟩)
  · exact hex 6 (by decide) (by decide) (diagonal_norm (.inl rfl) hk7 h6)
  · exact hex 22 (by decide) (by decide) (diagonal_norm (.inr rfl) hk7 h22)
  · apply hex 14 (by decide) (by decide)
    rw [hab] at h14 ⊢
    exact_mod_cast mixed_norm ha hb' h14

theorem residual_iff_sun :
    (∀ m : ℕ, 65536 < m → Squarefree m → m%8 = 7 → ¬EasyNorm m → DivisorCover m) ↔
      Sun413ii :=
  remaining_iff.symm.trans sun_equivalence

end FourSquares13
