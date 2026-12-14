namespace A264946Proof
open MvPolynomial
noncomputable section
abbrev LaurentRing := AddMonoidAlgebra ℝ (Fin 2 → ℤ)
def laurentU : LaurentRing := laurentProjection ℝ (X 0+X 1+X 2)
def laurentV : LaurentRing := laurentProjection ℝ (X 0*X 1+X 1*X 2+X 2*X 0)

def constantTerm : LaurentRing →ₗ[ℝ] ℝ where
  toFun p := p.coeff 0
  map_add' p q := by simp
  map_smul' c p := by simp

lemma laurentProjection_xyz :
    laurentProjection ℝ (X 0*X 1*X 2) = (1:LaurentRing) := by
  simp only [X, monomial_mul, one_mul]
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  have h : balancedExponent ((Finsupp.single 0 1+Finsupp.single 1 1)+Finsupp.single 2 1)=0 := by
    ext i
    fin_cases i <;> norm_num [balancedExponent, Finsupp.single_apply]
  rw [h]
  rfl

lemma laurentProjection_xyz_product :
    laurentProjection ℝ (X 0)*laurentProjection ℝ (X 1)*laurentProjection ℝ (X 2) = (1:LaurentRing) := by
  rw [← map_mul, ← map_mul, laurentProjection_xyz]

def rowLaurent (n : ℕ) : LaurentRing :=
  laurentProjection ℝ (MvPolynomial.map (Nat.castRingHom ℝ) (rowPolynomial n))

lemma rowLaurent_one : rowLaurent 1 = laurentU := by
  simp [rowLaurent, rowPolynomial_eq_total 0, rowTotal_zero, laurentU]
lemma rowLaurent_two : rowLaurent 2 = 2*laurentV := by
  simp only [rowLaurent, rowPolynomial_eq_total 1, rowTotal_one, map_add, map_mul, map_ofNat, map_X, laurentV]
lemma rowLaurent_three : rowLaurent 3 = laurentU*laurentV+3 := by
  simp only [rowLaurent, rowPolynomial_eq_total 2, rowTotal_two, map_add, map_mul,
    map_ofNat, map_X, laurentProjection_xyz_product, mul_one, laurentU, laurentV]

lemma rowLaurent_recurrence (n : ℕ) :
    rowLaurent (n+4) = laurentV*rowLaurent (n+2)+2*rowLaurent (n+1) := by
  simp only [rowLaurent, rowPolynomial_recurrence, map_add, map_mul, map_ofNat, map_X,
    laurentProjection_xyz_product, mul_one, laurentV]

lemma doubledRow_eq_rowLaurent (n : ℕ) (hn : 1 ≤ n) :
    doubledRow laurentU laurentV n = 2*rowLaurent n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 4
    · interval_cases n
      · simp [doubledRow, rowLaurent_one]
      · simp [doubledRow, rowLaurent_two]; ring
      · simp [doubledRow, rowLaurent_three]; ring
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4, by omega⟩
      rw [show m+4=(m+1)+3 by omega, doubledRow]
      rw [show m+1+1=m+2 by omega, ih (m+2) (by omega) (by omega),
        ih (m+1) (by omega) (by omega)]
      rw [show m+1+3=m+4 by omega, rowLaurent_recurrence]
      ring

lemma rowLaurent_count (n : ℕ) (hn : 2 ≤ n) :
    constantTerm (rowLaurent n^3) = (6*OMA.S_oeis_a264946.a n:ℕ) := by
  change (laurentProjection ℝ (MvPolynomial.map (Nat.castRingHom ℝ) (rowPolynomial n))^3).coeff 0 = _
  rw [← map_pow, ← map_pow]
  rw [laurentProjection_constant _ n (by
    simpa [mul_comm] using ((rowPolynomial_homogeneous n).pow 3).map (Nat.castRingHom ℝ))]
  rw [coeff_map, ← count_as_coefficient hn]
  rfl

lemma doubledRow_count (n : ℕ) (hn : 2 ≤ n) :
    constantTerm (doubledRow laurentU laurentV n^3) = 48*(OMA.S_oeis_a264946.a n:ℝ) := by
  rw [doubledRow_eq_rowLaurent n (by omega), mul_pow]
  have he : (2:LaurentRing)^3 = algebraMap ℝ LaurentRing 8 := by simp only [map_ofNat]; norm_num
  rw [he, ← Algebra.smul_def, map_smul, smul_eq_mul, rowLaurent_count n hn]
  push_cast
  ring
end
end A264946Proof
