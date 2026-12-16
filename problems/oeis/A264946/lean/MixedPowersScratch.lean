import Mathlib
namespace A264946Proof
open MvPolynomial Finset
noncomputable section

def exponent3 (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b,c]
@[simp] lemma exponent3_apply0 (a b c : ℕ) : exponent3 a b c 0 = a := rfl
@[simp] lemma exponent3_apply1 (a b c : ℕ) : exponent3 a b c 1 = b := rfl
@[simp] lemma exponent3_apply2 (a b c : ℕ) : exponent3 a b c 2 = c := rfl

def complementExponent : (Fin 3 →₀ ℕ) →+ (Fin 3 →₀ ℕ) where
  toFun d := exponent3 (d 1+d 2) (d 0+d 2) (d 0+d 1)
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' d e := by ext i; fin_cases i <;> simp; all_goals omega

lemma complementExponent_injective : Function.Injective complementExponent := by
  intro d e h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  change d 1+d 2=e 1+e 2 at h0
  change d 0+d 2=e 0+e 2 at h1
  change d 0+d 1=e 0+e 1 at h2
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

def complementPolynomial (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K :=
  AddMonoidAlgebra.mapDomainRingHom K complementExponent

lemma complementPolynomial_coeff {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin 3) K) (d : Fin 3 →₀ ℕ) :
    coeff (complementExponent d) (complementPolynomial K p) = coeff d p := by
  exact Finsupp.mapDomain_apply complementExponent_injective (AddMonoidAlgebra.coeff p) d

lemma complementPolynomial_X {K : Type*} [CommSemiring K] (i : Fin 3) :
    complementPolynomial K (X i) =
      ![X 1*X 2, X 0*X 2, X 0*X 1] i := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, X, monomial_mul, mul_one]
  all_goals congr 1; ext j; fin_cases j <;> simp [complementExponent, exponent3]

lemma complementPolynomial_sumX {K : Type*} [CommSemiring K] :
    complementPolynomial K (X 0+X 1+X 2) = X 0*X 1+X 1*X 2+X 2*X 0 := by
  simp only [map_add, complementPolynomial_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  simp only [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma coeff_pair_power {K : Type*} [CommSemiring K] (a b c n : ℕ) :
    coeff (exponent3 (b+c) (a+c) (a+b))
      ((X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) K)^n) =
      if a+b+c=n then ((a+b+c).factorial / (a.factorial*b.factorial*c.factorial) : ℕ) else 0 := by
  have h := complementPolynomial_coeff ((X 0+X 1+X 2 : MvPolynomial (Fin 3) K)^n)
    (exponent3 a b c)
  rw [map_pow, complementPolynomial_sumX] at h
  change coeff (exponent3 (b+c) (a+c) (a+b)) _ = _ at h
  rw [h]
  have hs : (X 0+X 1+X 2 : MvPolynomial (Fin 3) K) = ∑ i : Fin 3, X i := by simp [Fin.sum_univ_succ, add_assoc]
  rw [hs, coeff_sum_X_pow_of_fintype]
  have hd : (exponent3 a b c).sum (fun _ m => m) = a+b+c := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_succ, add_assoc]
  have hm : (exponent3 a b c).multinomial = (a+b+c).factorial/(a.factorial*b.factorial*c.factorial) := by
    rw [← Finsupp.multinomial_of_support_subset (s := univ) (subset_univ _)]
    exact Nat.multinomial_univ_three a b c
  rw [hd,hm]

lemma coeff_balanced_pair_power {K : Type*} [CommSemiring K] (m : ℕ) :
    coeff (exponent3 (2*m) (2*m) (2*m))
      ((X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) K)^(3*m)) =
      ((3*m).factorial / m.factorial^3 : ℕ) := by
  convert coeff_pair_power (K := K) m m m (3*m) using 1 <;> ring_nf
  simp
end
end A264946Proof
namespace A264946Proof
open MvPolynomial Finset
noncomputable section

def triCoeff (a b c : ℕ) : ℝ := (a+b+c).factorial /
  ((a.factorial:ℝ)*b.factorial*c.factorial)

lemma multinomial_three_real (a b c : ℕ) :
    (((a+b+c).factorial/(a.factorial*b.factorial*c.factorial) : ℕ):ℝ) = triCoeff a b c := by
  have h := Nat.multinomial_spec univ ![a,b,c]
  rw [Nat.multinomial_univ_three] at h
  simp [Fin.prod_univ_succ, Fin.sum_univ_succ, add_assoc, mul_assoc] at h
  unfold triCoeff
  apply (eq_div_iff (by positivity)).mpr
  have hh : ((a.factorial:ℝ)*b.factorial*c.factorial)*
      (((a+b+c).factorial/(a.factorial*b.factorial*c.factorial):ℕ):ℝ) = (a+b+c).factorial := by
    norm_cast
    simpa only [add_assoc, mul_assoc] using h
  nlinarith [hh]

lemma coeff_pair_power_real (a b c : ℕ) :
    coeff (exponent3 (b+c) (a+c) (a+b))
      ((X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(a+b+c)) = triCoeff a b c := by
  rw [coeff_pair_power, if_pos rfl, multinomial_three_real]

lemma coeff_mixed_monomial (a b c m : ℕ) :
    coeff (exponent3 (2*m+a+b+c) (2*m+a+b+c) (2*m+a+b+c))
      (monomial (exponent3 a b c) (1:ℝ)*
      (X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+a+b+c)) =
      triCoeff (m+a) (m+b) (m+c) := by
  have he : exponent3 (2*m+a+b+c) (2*m+a+b+c) (2*m+a+b+c) =
      exponent3 a b c + exponent3 ((m+b)+(m+c)) ((m+a)+(m+c)) ((m+a)+(m+b)) := by
    ext i
    fin_cases i <;> simp <;> omega
  rw [he, coeff_monomial_mul, one_mul]
  convert coeff_pair_power_real (m+a) (m+b) (m+c) using 1 <;> congr 2 <;> omega

lemma monomial_exponent3 (a b c : ℕ) :
    (monomial (exponent3 a b c) 1 : MvPolynomial (Fin 3) ℝ) = X 0^a*X 1^b*X 2^c := by
  simp only [X_pow_eq_monomial, monomial_mul, one_mul]
  apply congrArg (fun d => (monomial d (1:ℝ) : MvPolynomial (Fin 3) ℝ))
  ext i
  fin_cases i <;> simp [exponent3]

lemma coeff_mixed_X (a b c m : ℕ) :
    coeff (exponent3 (2*m+a+b+c) (2*m+a+b+c) (2*m+a+b+c))
      (X 0^a*X 1^b*X 2^c*
      (X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+a+b+c)) =
      triCoeff (m+a) (m+b) (m+c) := by
  rw [← monomial_exponent3]
  exact coeff_mixed_monomial a b c m

lemma triCoeff_perm01 (a b c : ℕ) : triCoeff a b c = triCoeff b a c := by
  unfold triCoeff
  rw [Nat.add_comm a b, mul_comm (a.factorial:ℝ) (b.factorial:ℝ)]

lemma triCoeff_perm12 (a b c : ℕ) : triCoeff a b c = triCoeff a c b := by
  unfold triCoeff
  congr 1
  · congr 2; omega
  · ring
end
end A264946Proof
namespace A264946Proof
open MvPolynomial
noncomputable section

lemma mixed_power_1 (m : ℕ) :
  coeff (exponent3 (2*m+1) (2*m+1) (2*m+1))
    ((X 0+X 1+X 2)^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) =
    1*triCoeff (m+0) (m+0) (m+1)+1*triCoeff (m+0) (m+1) (m+0)+1*triCoeff (m+1) (m+0) (m+0) := by
  have h0 := coeff_mixed_X 0 0 1 m
  rw [show 2*m+0+0+1=2*m+1 by omega, show 3*m+0+0+1=3*m+1 by omega] at h0
  have h1 := coeff_mixed_X 0 1 0 m
  rw [show 2*m+0+1+0=2*m+1 by omega, show 3*m+0+1+0=3*m+1 by omega] at h1
  have h2 := coeff_mixed_X 1 0 0 m
  rw [show 2*m+1+0+0=2*m+1 by omega, show 3*m+1+0+0=3*m+1 by omega] at h2
  have hp : ((X 0+X 1+X 2)^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) =
    C (1:ℝ)*(X 0^0*X 1^0*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1))+C (1:ℝ)*(X 0^0*X 1^1*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1))+C (1:ℝ)*(X 0^1*X 1^0*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) := by norm_num only [map_ofNat, map_one]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, h0, h1, h2]

lemma mixed_power_2 (m : ℕ) :
  coeff (exponent3 (2*m+2) (2*m+2) (2*m+2))
    ((X 0+X 1+X 2)^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) =
    1*triCoeff (m+0) (m+0) (m+2)+2*triCoeff (m+0) (m+1) (m+1)+1*triCoeff (m+0) (m+2) (m+0)+2*triCoeff (m+1) (m+0) (m+1)+2*triCoeff (m+1) (m+1) (m+0)+1*triCoeff (m+2) (m+0) (m+0) := by
  have h0 := coeff_mixed_X 0 0 2 m
  rw [show 2*m+0+0+2=2*m+2 by omega, show 3*m+0+0+2=3*m+2 by omega] at h0
  have h1 := coeff_mixed_X 0 1 1 m
  rw [show 2*m+0+1+1=2*m+2 by omega, show 3*m+0+1+1=3*m+2 by omega] at h1
  have h2 := coeff_mixed_X 0 2 0 m
  rw [show 2*m+0+2+0=2*m+2 by omega, show 3*m+0+2+0=3*m+2 by omega] at h2
  have h3 := coeff_mixed_X 1 0 1 m
  rw [show 2*m+1+0+1=2*m+2 by omega, show 3*m+1+0+1=3*m+2 by omega] at h3
  have h4 := coeff_mixed_X 1 1 0 m
  rw [show 2*m+1+1+0=2*m+2 by omega, show 3*m+1+1+0=3*m+2 by omega] at h4
  have h5 := coeff_mixed_X 2 0 0 m
  rw [show 2*m+2+0+0=2*m+2 by omega, show 3*m+2+0+0=3*m+2 by omega] at h5
  have hp : ((X 0+X 1+X 2)^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) =
    C (1:ℝ)*(X 0^0*X 1^0*X 2^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (2:ℝ)*(X 0^0*X 1^1*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (1:ℝ)*(X 0^0*X 1^2*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (2:ℝ)*(X 0^1*X 1^0*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (2:ℝ)*(X 0^1*X 1^1*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (1:ℝ)*(X 0^2*X 1^0*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) := by norm_num only [map_ofNat, map_one]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, h0, h1, h2, h3, h4, h5]

lemma mixed_power_3 (m : ℕ) :
  coeff (exponent3 (2*m+3) (2*m+3) (2*m+3))
    ((X 0+X 1+X 2)^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) =
    1*triCoeff (m+0) (m+0) (m+3)+3*triCoeff (m+0) (m+1) (m+2)+3*triCoeff (m+0) (m+2) (m+1)+1*triCoeff (m+0) (m+3) (m+0)+3*triCoeff (m+1) (m+0) (m+2)+6*triCoeff (m+1) (m+1) (m+1)+3*triCoeff (m+1) (m+2) (m+0)+3*triCoeff (m+2) (m+0) (m+1)+3*triCoeff (m+2) (m+1) (m+0)+1*triCoeff (m+3) (m+0) (m+0) := by
  have h0 := coeff_mixed_X 0 0 3 m
  rw [show 2*m+0+0+3=2*m+3 by omega, show 3*m+0+0+3=3*m+3 by omega] at h0
  have h1 := coeff_mixed_X 0 1 2 m
  rw [show 2*m+0+1+2=2*m+3 by omega, show 3*m+0+1+2=3*m+3 by omega] at h1
  have h2 := coeff_mixed_X 0 2 1 m
  rw [show 2*m+0+2+1=2*m+3 by omega, show 3*m+0+2+1=3*m+3 by omega] at h2
  have h3 := coeff_mixed_X 0 3 0 m
  rw [show 2*m+0+3+0=2*m+3 by omega, show 3*m+0+3+0=3*m+3 by omega] at h3
  have h4 := coeff_mixed_X 1 0 2 m
  rw [show 2*m+1+0+2=2*m+3 by omega, show 3*m+1+0+2=3*m+3 by omega] at h4
  have h5 := coeff_mixed_X 1 1 1 m
  rw [show 2*m+1+1+1=2*m+3 by omega, show 3*m+1+1+1=3*m+3 by omega] at h5
  have h6 := coeff_mixed_X 1 2 0 m
  rw [show 2*m+1+2+0=2*m+3 by omega, show 3*m+1+2+0=3*m+3 by omega] at h6
  have h7 := coeff_mixed_X 2 0 1 m
  rw [show 2*m+2+0+1=2*m+3 by omega, show 3*m+2+0+1=3*m+3 by omega] at h7
  have h8 := coeff_mixed_X 2 1 0 m
  rw [show 2*m+2+1+0=2*m+3 by omega, show 3*m+2+1+0=3*m+3 by omega] at h8
  have h9 := coeff_mixed_X 3 0 0 m
  rw [show 2*m+3+0+0=2*m+3 by omega, show 3*m+3+0+0=3*m+3 by omega] at h9
  have hp : ((X 0+X 1+X 2)^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) =
    C (1:ℝ)*(X 0^0*X 1^0*X 2^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^0*X 1^1*X 2^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^0*X 1^2*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (1:ℝ)*(X 0^0*X 1^3*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^1*X 1^0*X 2^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (6:ℝ)*(X 0^1*X 1^1*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^1*X 1^2*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^2*X 1^0*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^2*X 1^1*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (1:ℝ)*(X 0^3*X 1^0*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) := by norm_num only [map_ofNat, map_one]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
end
end A264946Proof
