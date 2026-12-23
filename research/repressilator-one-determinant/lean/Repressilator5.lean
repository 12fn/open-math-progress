import Mathlib

/-! Counterexample for n = 5 to Conjecture 1 of Tyler, Shiu and Walton (arXiv:1808.00595).
Order of the variables: r₁, p₁, r₂, p₂, ..., r₅, p₅ (indices mod 10), a(p) = 2/(1+p⁶), all other rates 1. -/

open Polynomial Matrix

namespace Repressilator5

/-- System (2) for n = 5: even index = mRNA, odd index = protein. -/
noncomputable def field (x : Fin 10 → ℝ) : Fin 10 → ℝ := fun i =>
  if i.val % 2 = 0 then 2 / (1 + x (i - 1) ^ 6) - x i else x (i - 1) - x i

/-- The Jacobian at the steady state (1, ..., 1). -/
def J : Matrix (Fin 10) (Fin 10) ℝ := fun i j =>
  (if j = i - 1 then (if i.val % 2 = 0 then -3 else 1) else 0) - (if j = i then 1 else 0)

/-- Hurwitz matrix of size m of a polynomial of degree N: entry (i,j) (from 1) is the coefficient of x^(N-(2i-j)). -/
noncomputable def hurwitz (P : ℝ[X]) (N m : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun i j =>
  if j.val + 1 ≤ 2 * (i.val + 1) ∧ 2 * (i.val + 1) - (j.val + 1) ≤ N
  then P.coeff (N - (2 * (i.val + 1) - (j.val + 1))) else 0

theorem steady : field (fun _ => 1) = 0 := by
  funext i
  simp only [field, Pi.zero_apply]
  split_ifs <;> norm_num

theorem jacobian : HasFDerivAt field (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) (fun _ => 1) := by
  rw [hasFDerivAt_pi']
  intro i
  have h1 : HasFDerivAt (fun x : Fin 10 → ℝ => x (i - 1)) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) (i - 1)) (fun _ => 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) (i - 1)).hasFDerivAt
  have h0 : HasFDerivAt (fun x : Fin 10 → ℝ => x i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) i) (fun _ => 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) i).hasFDerivAt
  have ha : HasDerivAt (fun p : ℝ => 2 / (1 + p ^ 6)) (-3) 1 := by
    have h := ((hasDerivAt_pow 6 (1 : ℝ)).const_add 1)
    have := (hasDerivAt_const (1 : ℝ) (2 : ℝ)).div h (by norm_num)
    exact this.congr_deriv (by norm_num)
  by_cases hi : i.val % 2 = 0
  · have e : (fun x : Fin 10 → ℝ => field x i) = fun x => 2 / (1 + x (i - 1) ^ 6) - x i := by
      funext x; simp [field, hi]
    rw [e]
    refine ((HasDerivAt.comp_hasFDerivAt (fun _ : Fin 10 => (1 : ℝ)) ha h1).sub h0).congr_fderiv ?_
    ext v
    simp [J, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, hi]
  · have e : (fun x : Fin 10 → ℝ => field x i) = fun x => x (i - 1) - x i := by
      funext x; simp [field, hi]
    rw [e]
    refine (h1.sub h0).congr_fderiv ?_
    ext v
    simp [J, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, hi]

/-- Minor of xI - J for the entry (0,0). -/
noncomputable def A : Matrix (Fin (8 + 1)) (Fin (8 + 1)) ℝ[X] := fun i j =>
  if j = i then X + 1 else if j.val + 1 = i.val then (if i.val % 2 = 0 then -1 else C 3) else 0

/-- Minor of xI - J for the entry (0,9). -/
noncomputable def B : Matrix (Fin (8 + 1)) (Fin (8 + 1)) ℝ[X] := fun i j =>
  if j = i then (if i.val % 2 = 0 then -1 else C 3) else if j.val = i.val + 1 then X + 1 else 0

theorem det_A : A.det = (X + 1) ^ 9 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [A]
  · intro i j h
    change i < j at h
    have h1 : j ≠ i := ne_of_gt h
    have h2 : ¬ (j.val + 1 = i.val) := by have := Fin.lt_def.mp h; omega
    simp [A, h1, h2]

theorem det_B : B.det = -(C 3) ^ 4 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [B, Fin.prod_univ_succ]; ring
  · intro i j h
    change j < i at h
    have h1 : j ≠ i := ne_of_lt h
    have h2 : ¬ (j.val = i.val + 1) := by have := Fin.lt_def.mp h; omega
    simp [B, h1, h2]

theorem entry0 : J.charmatrix 0 0 = X + 1 := by
  rw [Matrix.charmatrix_apply]; simp [J, Matrix.diagonal, Fin.ext_iff]

theorem entry9 : J.charmatrix 0 9 = C 3 := by
  rw [Matrix.charmatrix_apply]; simp [J, Matrix.diagonal, Fin.ext_iff]

theorem entryz (j : Fin 10) (h : j ≠ 0 ∧ j ≠ 9) : J.charmatrix 0 j = 0 := by
  have h3 : j ≠ 0 - 1 := by
    rw [show (0 - 1 : Fin 10) = 9 by decide]; exact h.2
  rw [Matrix.charmatrix_apply_ne _ _ _ h.1.symm]
  simp only [J, if_neg h.1, if_neg h3]; simp

theorem c243 : (C 243 : ℝ[X]) = C 3 ^ 5 := by rw [← C_pow]; norm_num

/-- Expansion along the first row when only its first and last entries are nonzero. -/
theorem expand {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ[X])
    (h : ∀ j, j ≠ 0 ∧ j ≠ Fin.last (n + 1) → M 0 j = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det +
      (-1) ^ (n + 1) * M 0 (Fin.last (n + 1)) * (M.submatrix Fin.succ (Fin.succAbove (Fin.last (n + 1)))).det := by
  rw [Matrix.det_succ_row_zero, Fintype.sum_eq_add (0 : Fin (n + 2)) (Fin.last (n + 1))
    (Fin.last_pos).ne (fun j hj => by rw [h j hj, mul_zero, zero_mul])]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_last]

/-- The same with a free size N = n + 2 and explicit index maps. -/
theorem expand' {n N : ℕ} (hN : N = n + 2) (M : Matrix (Fin N) (Fin N) ℝ[X]) (a b : Fin N)
    (ha : a.val = 0) (hb : b.val = n + 1) (h : ∀ j, j ≠ a ∧ j ≠ b → M a j = 0)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X])
    (hA : ∀ i j : Fin (n + 1), M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = A i j)
    (hB : ∀ i j : Fin (n + 1), M ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ = B i j) :
    M.det = M a a * A.det + (-1) ^ (n + 1) * M a b * B.det := by
  subst hN
  obtain rfl : a = 0 := Fin.ext ha
  obtain rfl : b = Fin.last (n + 1) := Fin.ext hb
  have eA : M.submatrix Fin.succ (Fin.succAbove 0) = A := by
    ext1 i j; rw [← hA i j, Matrix.submatrix_apply, Fin.succAbove_zero]; rfl
  have eB : M.submatrix Fin.succ (Fin.succAbove (Fin.last (n + 1))) = B := by
    ext1 i j; rw [← hB i j, Matrix.submatrix_apply, Fin.succAbove_last]; rfl
  rw [expand M h, eA, eB]

theorem minor_A (i j : Fin 9) : J.charmatrix ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = A i j := by
  rw [Matrix.charmatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [J, A, Matrix.diagonal, Fin.ext_iff]

theorem minor_B (i j : Fin 9) : J.charmatrix ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ = B i j := by
  rw [Matrix.charmatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [J, B, Matrix.diagonal, Fin.ext_iff]

theorem charpoly_J : J.charpoly = (X + 1) ^ 10 + C 243 := by
  have key := expand' (n := 8) (N := 10) (by norm_num) J.charmatrix 0 9 (by decide) (by decide) entryz A B minor_A minor_B
  have hs : ((-1 : ℝ[X])) ^ (8 + 1) = -1 := Odd.neg_one_pow (by decide)
  rw [det_A, det_B, entry0, entry9, hs] at key
  rw [Matrix.charpoly, key, c243]; ring

set_option maxHeartbeats 2000000 in
theorem det_pos : 0 < (hurwitz ((X + 1) ^ 10 + C 243) 10 9).det := by
  let H : Matrix (Fin 9) (Fin 9) ℤ :=
   !![10, 1, 0, 0, 0, 0, 0, 0, 0;
     120, 45, 10, 1, 0, 0, 0, 0, 0;
     252, 210, 120, 45, 10, 1, 0, 0, 0;
     120, 210, 252, 210, 120, 45, 10, 1, 0;
     10, 45, 120, 210, 252, 210, 120, 45, 10;
     0, 244, 10, 45, 120, 210, 252, 210, 120;
     0, 0, 0, 244, 10, 45, 120, 210, 252;
     0, 0, 0, 0, 0, 244, 10, 45, 120;
     0, 0, 0, 0, 0, 0, 0, 244, 10]
  let U : Matrix (Fin 9) (Fin 9) ℤ :=
   !![1, -1, 1, -5, 5, -3, 54912, 32851104, 7190988640;
     0, 10, -10, 50, -50, 30, -549120, -328511040, -71909886400;
     0, 0, 33, -197, 210, -130, 2439345, 1364343552, 309935933824;
     0, 0, 0, 320, -450, 310, -6272490, -2802571200, -726333087040;
     0, 0, 0, 0, 429, -415, 10108810, 1931163165, 924081864640;
     0, 0, 0, 0, 0, 256, -10070074, 3791686302, -459194781760;
     0, 0, 0, 0, 0, 0, 5132985, -10070110595, -126653078555;
     0, 0, 0, 0, 0, 0, 0, 8106205376, -295277330098;
     0, 0, 0, 0, 0, 0, 0, 0, 1054979478245]
  let T : Matrix (Fin 9) (Fin 9) ℤ :=
   !![10, 0, 0, 0, 0, 0, 0, 0, 0;
     120, 330, 0, 0, 0, 0, 0, 0, 0;
     252, 1848, 2112, 0, 0, 0, 0, 0, 0;
     120, 1980, 6336, 27456, 0, 0, 0, 0, 0;
     10, 440, 3520, 45760, 36608, 0, 0, 0, 0;
     0, 2440, -2110, 24630, 21130, 23930, 0, 0, 0;
     0, 0, 0, 78080, -105510, 83010, -1266594590, 0, 0;
     0, 0, 0, 0, 0, 62464, -2405768206, 1189249593658, 0;
     0, 0, 0, 0, 0, 0, 0, 1977914111744, -61497873761462]
  have hHU : H * U = T := by decide +kernel
  have hU : U.det = ∏ i, U i i := Matrix.det_of_isUpperTriangular (by
    intro i j h
    change j < i at h
    fin_cases i <;> fin_cases j <;> first | (exact absurd h (by decide)) | rfl)
  have hT : T.det = ∏ i, T i i := Matrix.det_of_isLowerTriangular T (by
    intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> first | (exact absurd h (by decide)) | rfl)
  have hUp : 0 < ∏ i, U i i := by decide +kernel
  have hTp : 0 < ∏ i, T i i := by decide +kernel
  have hH : 0 < H.det := by
    have h := congrArg Matrix.det hHU
    rw [Matrix.det_mul, hU, hT] at h
    rw [← h] at hTp
    exact pos_of_mul_pos_left hTp hUp.le
  have e : hurwitz ((X + 1) ^ 10 + C 243) 10 9 = H.map (Int.castRingHom ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hurwitz, H, Polynomial.coeff_X_add_one_pow, Polynomial.coeff_C, Nat.choose] <;> norm_num
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simpa using hH

theorem unstable : ∃ z : ℂ, 0 < z.re ∧ ((J.charpoly).map (algebraMap ℝ ℂ)).IsRoot z := by
  refine ⟨-1 + (Real.sqrt 3 : ℂ) * Complex.exp ((Real.pi / 10 : ℝ) * Complex.I), ?_, ?_⟩
  · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have h : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 10) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_six] at h
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hp : 0 < Real.sqrt 3 := by positivity
    simp only [Complex.neg_re, Complex.one_re]
    nlinarith
  · rw [charpoly_J, Polynomial.IsRoot.def]
    have h3 : (Real.sqrt 3 : ℂ) ^ 10 = 243 := by
      have : Real.sqrt 3 ^ 10 = 243 := by
        rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
      exact_mod_cast this
    have he : Complex.exp ((Real.pi / 10 : ℝ) * Complex.I) ^ 10 = -1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
      congr 1; push_cast; ring
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_C, eval_add, eval_pow, eval_X, eval_one, eval_C]
    rw [show (-1 + (Real.sqrt 3 : ℂ) * Complex.exp ((Real.pi / 10 : ℝ) * Complex.I) + 1) =
      (Real.sqrt 3 : ℂ) * Complex.exp ((Real.pi / 10 : ℝ) * Complex.I) by ring, mul_pow, h3, he]
    norm_num

/-- D₉ > 0 at the steady state, and yet the Jacobian there has an eigenvalue with positive real part. -/
theorem conjecture_fails_n5 :
    field (fun _ => 1) = 0 ∧
    HasFDerivAt field (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) (fun _ => 1) ∧
    0 < (hurwitz J.charpoly 10 9).det ∧
    ∃ z : ℂ, 0 < z.re ∧ ((J.charpoly).map (algebraMap ℝ ℂ)).IsRoot z :=
  ⟨steady, jacobian, by rw [charpoly_J]; exact det_pos, unstable⟩

end Repressilator5

#print axioms Repressilator5.conjecture_fails_n5
