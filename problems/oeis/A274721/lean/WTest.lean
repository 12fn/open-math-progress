import Mathlib

namespace OMA.A274721.Interpolation
open Polynomial
noncomputable section

def theta (P : ℂ[X]) := X * derivative P

theorem theta_coeff (P : ℂ[X]) (j : ℕ) : (theta P).coeff j = P.coeff j * j := by
  cases j with
  | zero => simp [theta]
  | succ n => simp [theta,coeff_derivative]

theorem theta_le (P : ℂ[X]) : (theta P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [theta_coeff,coeff_eq_zero_of_natDegree_lt hj,zero_mul]

def wr (n : ℕ) (F G : ℂ[X]) := C (n:ℂ)*(F*G) + F*theta G - theta F*G

theorem wr_le (n : ℕ) (F G : ℂ[X]) :
    (wr n F G).natDegree ≤ F.natDegree + G.natDegree := by
  unfold wr
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le)
    · exact natDegree_mul_le.trans (Nat.add_le_add_left (theta_le _) _)
  · exact natDegree_mul_le.trans (Nat.add_le_add_right (theta_le _) _)



theorem wr_ne {n : ℕ} {F G : ℂ[X]} (hf : F ≠ 0) (hg : G ≠ 0)
    (hn : F.natDegree < n) : wr n F G ≠ 0 := by
  have e : (wr n F G).coeff (F.natDegree + G.natDegree) =
      ((n:ℂ) + G.natDegree - F.natDegree) * F.leadingCoeff * G.leadingCoeff := by
    rw [wr,coeff_sub,coeff_add,coeff_C_mul,coeff_mul_degree_add_degree,
      coeff_mul_add_eq_of_natDegree_le le_rfl (theta_le G),
      coeff_mul_add_eq_of_natDegree_le (theta_le F) le_rfl,theta_coeff,theta_coeff,
      coeff_natDegree,coeff_natDegree]
    ring
  have h : (n:ℂ) + G.natDegree - F.natDegree ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show n + G.natDegree ≠ F.natDegree by omega)
  intro he
  rw [he,coeff_zero] at e
  exact mul_ne_zero (mul_ne_zero h (leadingCoeff_ne_zero.mpr hf))
    (leadingCoeff_ne_zero.mpr hg) e.symm

theorem theta_shift (n : ℕ) (c : ℂ) (F G : ℂ[X]) :
    theta (F + C c * X^n * G) =
      theta F + C c * X^n * (C (n:ℂ) * G + theta G) := by
  cases n with
  | zero => simp [theta]; ring
  | succ m =>
    simp only [theta,map_add,derivative_mul,derivative_C,derivative_X_pow,
      Nat.add_sub_cancel]
    rw [pow_succ]
    ring

theorem wr_id (n : ℕ) (c : ℂ) (F G : ℂ[X]) :
    wr n F G = (F + C c * X^n * G) * (C (n:ℂ) * G + theta G) -
      theta (F + C c * X^n * G) * G := by
  rw [theta_shift,wr]
  ring


theorem theta_dvd {P R : ℂ[X]} {k : ℕ} (h : R^(k+1) ∣ P) :
    R^k ∣ theta P := by
  obtain ⟨Q,rfl⟩ := h
  unfold theta
  apply dvd_mul_of_dvd_right
  rw [derivative_mul,derivative_pow,Nat.add_sub_cancel]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow R (by omega)) _)

theorem wr_dvd {n k : ℕ} {F G R : ℂ[X]} {c : ℂ}
    (h : R^(k+1) ∣ F + C c * X^n * G) : R^k ∣ wr n F G := by
  rw [wr_id n c]
  exact dvd_sub (dvd_mul_of_dvd_left ((pow_dvd_pow R (by omega : k ≤ k+1)).trans h) _)
    (dvd_mul_of_dvd_left (theta_dvd h) _)

theorem three_roots {P : ℂ[X]} {u v w : ℂ} {a b d : ℕ}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : (X-C u)^a ∣ P) (hv : (X-C v)^b ∣ P) (hw : (X-C w)^d ∣ P)
    (h : P.natDegree < a+b+d) : P = 0 := by
  by_contra ne
  have cop : ∀ {s t : ℂ} {k j : ℕ}, s ≠ t → IsCoprime ((X-C s)^k) ((X-C t)^j) :=
    fun e => (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr e))).pow
  have dv := ((cop huw).mul_left (cop hvw)).mul_dvd ((cop huv).mul_dvd hu hv) hw
  have bd := natDegree_le_of_dvd dv ne
  have nn : ∀ (t : ℂ) (j : ℕ), (X-C t)^j ≠ 0 := fun t j => pow_ne_zero j (X_sub_C_ne_zero t)
  rw [natDegree_mul (mul_ne_zero (nn _ _) (nn _ _)) (nn _ _),
    natDegree_mul (nn _ _) (nn _ _)] at bd
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at bd
  exact h.not_ge bd


theorem strip_shift {r c : ℂ} {k n : ℕ} {G : ℂ[X]} (hr : r ≠ 0) (hc : c ≠ 0)
    (h : (X-C r)^k ∣ 0 + C c * X^n * G) : (X-C r)^k ∣ G := by
  have cp : IsCoprime (X-C r) X := by
    simpa using isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr hr))
  apply (show IsCoprime ((X-C r)^k) (X^n) from cp.pow).dvd_of_dvd_mul_left
  have d := dvd_mul_of_dvd_right h (C c⁻¹)
  rwa [zero_add,mul_assoc (C c),← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at d

/-- Injectivity of the two-block interpolation system with three distinct centres. -/
theorem interpolation {n l k j : ℕ} {u v w c : ℂ} {F G : ℂ[X]}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hc : c ≠ 0)
    (hl : l ≤ n) (hf : F.natDegree < l) (hg : G.natDegree < l)
    (hcount : 2*l ≤ 2*k+j+1)
    (hu : (X-C u)^(k+1) ∣ F + C 1 * X^n * G)
    (hv : (X-C v)^(k+1) ∣ F + C 1 * X^n * G)
    (hw : (X-C w)^(j+1) ∣ F + C c * X^n * G) :
    F = 0 ∧ G = 0 := by
  by_cases ef : F = 0
  · subst F
    exact ⟨rfl,three_roots huv huw hvw (strip_shift hu0 one_ne_zero hu)
      (strip_shift hv0 one_ne_zero hv) (strip_shift hw0 hc hw) (by omega)⟩
  by_cases eg : G = 0
  · simp only [eg,mul_zero,add_zero] at hu hv hw
    exact ⟨three_roots huv huw hvw hu hv hw (by omega),eg⟩
  have bd := wr_le n F G
  exact False.elim (wr_ne ef eg (hf.trans_le hl)
    (three_roots huv huw hvw (wr_dvd hu) (wr_dvd hv) (wr_dvd hw) (by omega)))

end
end OMA.A274721.Interpolation

#print axioms OMA.A274721.Interpolation.interpolation
