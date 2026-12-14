namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

def dominantPolynomial : Polynomial ℝ :=
  6*Polynomial.X^2*(10*Polynomial.X^3-114*Polynomial.X^2+120*Polynomial.X+1)
def lowerPolynomial : Polynomial ℝ :=
  (46*Polynomial.X^4-374*Polynomial.X^3+330*Polynomial.X^2+22*Polynomial.X+1)*
    (1-2*Polynomial.X)
def dominantShift : PowerSeries ℝ :=
  dominantPolynomial.eval₂ C X *
    (geomTwo*(geomTwo*normalizedHyperSeries.subst alphaNorm)) -
  lowerPolynomial.eval₂ C X *
    (mk (fun k => (-1:ℝ)^k)*(mk (fun k => (-1:ℝ)^k)*normalizedLowerSeries.subst alphaNorm))

lemma dominantShift_limit :
    CoeffLimit dominantShift (1215/512*(Real.sqrt 3/(2*Real.pi))) := by
  have hf : CoeffLimit (normalizedHyperSeries.subst alphaNorm) (Real.sqrt 3/(2*Real.pi)) :=
    dominant_hyper_limit
  have hg : CoeffLimit (normalizedLowerSeries.subst alphaNorm) 0 := lower_hyper_limit
  have h1 := (hf.invOneSubTwo_mul.invOneSubTwo_mul).polynomial_mul dominantPolynomial
  have h2 := ((hg.geom_mul (-1) (by norm_num)).geom_mul (-1) (by norm_num)).polynomial_mul lowerPolynomial
  convert h1.sub h2 using 1
  · rfl
  · norm_num [dominantPolynomial, lowerPolynomial, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow]
    ring

lemma CoeffLimit.constant (c : ℝ) : CoeffLimit (C c) 0 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [coeff_C, hn.ne']

lemma CoeffLimit.tail {p : PowerSeries ℝ} {c : ℝ} (hp : CoeffLimit p c) :
    CoeffLimit (mk (fun n => coeff (n+1) p)) (8*c) := by
  have hh := hp.sub (CoeffLimit.constant (coeff 0 p))
  simp only [sub_zero] at hh
  have he : p-C (coeff 0 p) = X*mk (fun n => coeff (n+1) p) := by
    ext n
    cases n <;> simp [coeff_succ_X_mul, coeff_C]
  rw [he] at hh
  exact hh.of_X_mul

lemma CoeffLimit.shift {p : PowerSeries ℝ} {c : ℝ} (hp : CoeffLimit p c) (k : ℕ) :
    CoeffLimit (mk (fun n => coeff (n+k) p)) (8^k*c) := by
  induction k with
  | zero => simpa only [CoeffLimit, Nat.add_zero, coeff_mk, pow_zero, one_mul] using hp
  | succ k ih =>
    convert ih.tail using 1
    · ext n; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · ring

def dominantSequence (n : ℕ) : ℝ := coeff (n+3) dominantShift

lemma dominantSequence_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*dominantSequence n/8^n) atTop
      (𝓝 (1215*(Real.sqrt 3/(2*Real.pi)))) := by
  have h := dominantShift_limit.shift 3
  simpa only [CoeffLimit, coeff_mk, dominantSequence,
    show (8:ℝ)^3*(1215/512*(Real.sqrt 3/(2*Real.pi)))=1215*(Real.sqrt 3/(2*Real.pi)) by ring] using h
end
end A264946Proof
