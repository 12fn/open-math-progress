import Mathlib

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

#print axioms FourSquares13.squarefree_reduction
#print axioms FourSquares13.exact_large_factor_examples
#print axioms FourSquares13.strict_local_gap
#print axioms FourSquares13.prime_obstruction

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
#print axioms FourSquares13.reduction
