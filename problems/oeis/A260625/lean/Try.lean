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

#print axioms mixed_norm
#print axioms diagonal_norm
