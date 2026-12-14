namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

def CoeffLimit (p : PowerSeries ℝ) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)*coeff n p/8^n) atTop (𝓝 c)

lemma CoeffLimit.add {p q : PowerSeries ℝ} {a b : ℝ}
    (hp : CoeffLimit p a) (hq : CoeffLimit q b) : CoeffLimit (p+q) (a+b) := by
  unfold CoeffLimit at *
  convert Filter.Tendsto.add hp hq using 1
  ext n
  simp only [map_add]
  ring

lemma CoeffLimit.sub {p q : PowerSeries ℝ} {a b : ℝ}
    (hp : CoeffLimit p a) (hq : CoeffLimit q b) : CoeffLimit (p-q) (a-b) := by
  unfold CoeffLimit at *
  convert Filter.Tendsto.sub hp hq using 1
  ext n
  simp only [map_sub]
  ring

lemma CoeffLimit.C_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) (c : ℝ) :
    CoeffLimit (C c*p) (c*a) := by
  unfold CoeffLimit at *
  convert hp.const_mul c using 1
  ext n
  simp only [coeff_C_mul]
  ring

lemma CoeffLimit.X_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) :
    CoeffLimit (X*p) (a/8) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (normalization_succ hp).div_const 8
  apply h.congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, coeff_succ_X_mul, pow_add, pow_one]
  ring

lemma CoeffLimit.of_X_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit (X*p) a) :
    CoeffLimit p (8*a) := by
  have h := ((tendsto_add_atTop_iff_nat 1).mpr hp).const_mul 8
  apply normalization_of_succ
  apply h.congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, coeff_succ_X_mul, pow_add, pow_one]
  field_simp

lemma CoeffLimit.geom_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a)
    (r : ℝ) (hr : |r| < 8) : CoeffLimit (mk (fun k => r^k)*p) (a/(1-r/8)) :=
  coeff_geometric_mul_limit p r a hr hp

lemma CoeffLimit.invOneSubTwo_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) :
    CoeffLimit (geomTwo*p) (a/(1-2/8)) := by
  have he : geomTwo = mk (fun k => (2:ℝ)^k) := by
    ext k
    simp [geomTwo, coeff_rescale, invOneSubPow_val_succ_eq_mk_add_choose ℝ 0]
  rw [he]
  exact hp.geom_mul 2 (by norm_num)

lemma CoeffLimit.X_pow_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) (k : ℕ) :
    CoeffLimit (X^k*p) (a/8^k) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    simpa only [pow_succ, mul_assoc, mul_left_comm, div_div] using ih.X_mul

lemma CoeffLimit.polynomial_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a)
    (P : Polynomial ℝ) :
    CoeffLimit (P.eval₂ C X * p) (P.eval (1/8) * a) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [Polynomial.eval₂_add, Polynomial.eval_add, add_mul] using hP.add hQ
  | monomial k c =>
    convert (hp.X_pow_mul k).C_mul c using 1
    · simp [Polynomial.eval₂_monomial, mul_assoc]
    · simp only [Polynomial.eval_monomial, one_div_pow]
      ring
end
end A264946Proof
