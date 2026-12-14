import Lift
namespace A401895
open Polynomial
set_option maxHeartbeats 2000000

noncomputable def cubePoly (a b c d : ℤ) : ℤ[X] :=
  monomial 3 a + monomial 2 b + monomial 1 c + monomial 0 d

theorem cube_coeffs (a b c d : ℤ) (i : ℕ) :
    (cubePoly a b c d).coeff i =
      (if 3 = i then a else 0)+(if 2=i then b else 0)+
      (if 1=i then c else 0)+(if 0=i then d else 0) := by
  simp only [cubePoly,coeff_add,coeff_monomial]

theorem cube_deg (a b c d : ℤ) : (cubePoly a b c d).natDegree ≤ 3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp [cube_coeffs,show 3 ≠ n by omega,show 2 ≠ n by omega,show 1 ≠ n by omega,show 0 ≠ n by omega]

theorem cube_eval (a b c d q : ℤ) :
    (cubePoly a b c d).eval q = a*q^3+b*q^2+c*q+d := by simp [cubePoly]

theorem cube_leading {a b c d : ℤ} (ha : a ≠ 0) : (cubePoly a b c d).leadingCoeff = a := by
  have h : (cubePoly a b c d).coeff 3 = a := by simp [cube_coeffs]
  rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero (cube_deg ..) (h.trans_ne ha), h]

private theorem cube_bound {a b c d M : ℤ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hc : |c| ≤ M) (hd : |d| ≤ M) (i : ℕ) : |(cubePoly a b c d).coeff i| ≤ M := by
  by_cases hi : i ≤ 3
  · interval_cases i <;> simp_all [cube_coeffs]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (cube_deg ..) (by omega)),abs_zero]
    exact (abs_nonneg _).trans ha

theorem cube_product_bound {U V : ℤ[X]} {K M : ℤ}
    (ud : U.natDegree ≤ 3) (vd : V.natDegree ≤ 3)
    (hu : ∀ i, |U.coeff i| ≤ M) (hv : ∀ i, |V.coeff i| ≤ M) (i : ℕ) :
    |(U*V - C K*(X^6-1)).coeff i| ≤ 7*M^2+|K| := by
  have mp : 0 ≤ M := (abs_nonneg _).trans (hu 0)
  have mulb : |(U*V).coeff i| ≤ 7*M^2 := by
    by_cases len : i ≤ 6
    · rw [coeff_mul]
      calc
        _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, |U.coeff x.1 * V.coeff x.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (Finset.HasAntidiagonal.antidiagonal i).card • M^2 := by
          apply Finset.sum_le_card_nsmul
          intro x _
          rw [abs_mul,pow_two]
          exact mul_le_mul (hu _) (hv _) (abs_nonneg _) mp
        _ ≤ 7*M^2 := by
          simp only [Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
          exact mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add ud vd)) (by omega)),abs_zero]
      positivity
  have rest : |(C K*(X^6-1)).coeff i| ≤ |K| := by
    rw [coeff_C_mul,coeff_sub,coeff_X_pow,coeff_one]
    split_ifs <;> simp_all
  rw [coeff_sub]
  exact (abs_sub _ _).trans (add_le_add mulb rest)

theorem canonical_no_middle {q A B X Y u v x y : ℤ}
    (qbig : 10^54 ≤ q)
    (Apre : 2331*A=2000*(q-1)) (Bpre : 1000*B=777*q)
    (Xpre : X=777) (Ypre : 2331*Y=2*(q-1))
    (up : 0 ≤ u) (ul : u < q) (vp : 0 ≤ v) (vl : v < q)
    (xx : x=A*q^2+u*q+X) (yy : y=B*q^2+v*q+Y)
    (lo : 3*(B*u+A*v) ≤ 2*q^2) (hi : 2*q^2-3*(q+A+B) ≤ 3*(B*u+A*v))
    (cong : q ∣ 2+3*X*v+3*Y*u) : 3*x*y+2 ≠ 2*q^6 := by
  intro prod
  subst X
  have qp : 0 < q := lt_of_lt_of_le (by decide : (0:ℤ)<10^54) qbig
  let i := 5433561*u+6000000*v-4662000*q
  have form : i*q = 2331000*(3*(B*u+A*v)-2*q^2)+6000000*v := by
    dsimp only [i]
    linear_combination -6993*u*Bpre - 3000*v*Apre
  have Ap : A ≤ q := by linarith only [Apre,qbig]
  have Bp : B ≤ q := by linarith only [Bpre,qbig]
  have ib : -30000000 ≤ i ∧ i ≤ 30000000 := by
    constructor
    · apply le_of_mul_le_mul_right (a:=q) _ qp
      linarith only [form,hi,vp,Ap,Bp,qp]
    · apply le_of_mul_le_mul_right (a:=q) _ qp
      linarith only [form,lo,vl.le,qp]
  obtain ⟨z,hz⟩ := cong
  let j := 2331*z-6*u
  have form2 : -6*u+5433561*v+4662 = j*q := by
    dsimp only [j]
    linear_combination 2331*hz-3*u*Ypre
  have jb : -6000000 ≤ j ∧ j ≤ 6000000 := by
    constructor
    · apply le_of_mul_le_mul_right (a:=q) _ qp
      linarith only [form2,ul.le,vp,qbig]
    · apply le_of_mul_le_mul_right (a:=q) _ qp
      linarith only [form2,vl.le,up,qbig]
  let D : ℤ := 29523621140721
  let H : ℤ := 68819560879020651000
  let K : ℤ := 3157421306387486425429616589642534000000
  let u₂ := 5433561*4662000-6000000*j
  let u₁ := 5433561*i+6000000*4662
  let v₂ := 5433561*j+6*4662000
  let v₁ := -5433561*4662+6*i
  have uq : D*u = u₂*q+u₁ := by
    dsimp only [D,u₂,u₁,i]
    linear_combination 6000000*form2
  have vq : D*v = v₂*q+v₁ := by
    dsimp only [D,v₂,v₁,i]
    linear_combination 5433561*form2
  let U := cubePoly (2000000*D) (-2000000*D+2331000*u₂) (2331000*u₁) (777*H)
  let V := cubePoly (1811187*D) (2331000*v₂) (2331000*v₁+2000*D) (-2000*D)
  have Ueq : U.eval q=H*x := by
    dsimp only [U];rw [cube_eval,xx]
    dsimp only [H,D] at uq ⊢
    linear_combination -1000*29523621140721*q^2*Apre-2331000*q*uq
  have Veq : V.eval q=H*y := by
    dsimp only [V];rw [cube_eval,yy]
    dsimp only [H,D] at vq ⊢
    linear_combination -2331*29523621140721*q^2*Bpre-1000*29523621140721*Ypre-2331000*q*vq
  have boundU (n : ℕ) : |U.coeff n| ≤ 10^24 := by
    apply cube_bound <;> dsimp [u₂,u₁,D,H] <;> rw [abs_le] <;> constructor <;> omega
  have boundV (n : ℕ) : |V.coeff n| ≤ 10^24 := by
    apply cube_bound <;> dsimp [v₂,v₁,D,H] <;> rw [abs_le] <;> constructor <;> omega
  have final := bounded_factor_ends (u:=U) (v:=V) (c:=K) (m:=6) (by decide)
    (by decide) (show 1 < q by omega)
    (fun n => (cube_product_bound (cube_deg ..) (cube_deg ..) boundU boundV n).trans_lt
      (by dsimp [K];omega)) (by rw [Ueq,Veq];dsimp [H,K];nlinarith only [prod])
  change |(cubePoly _ _ _ _).coeff 0| = |(cubePoly _ _ _ _).leadingCoeff| at final
  rw [cube_leading (by dsimp [D];decide)] at final
  norm_num [cube_coeffs,H,D] at final

end A401895
