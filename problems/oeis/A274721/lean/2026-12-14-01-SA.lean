import RJ
namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

theorem cross_dvd {P F G A B T : ℂ[X]} (h : P ∣ A + T * B) (g : P ∣ F + T * G) :
    P ∣ A*G-B*F := by
  have he : A*G-B*F = (A+T*B)*G-B*(F+T*G) := by ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right g _)

def Fits (n k D : ℕ) (u : ℂ) (A B : ℂ[X]) :=
  (q.map ι)^k ∣ A + X^n * B ∧ (X-C α)^D ∣ A + C u * X^n * B

theorem same {A B F G : ℂ[X]} {u : ℂ} (hk : 2*k+D+2 = 2*l)
    (ha : A.natDegree+1 < l) (hb : B.natDegree+1 < l)
    (hf : F.natDegree < l) (hg : G.natDegree < l)
    (hx : Fits n k D u A B) (hy : Fits n k D u F G) : A*G = B*F := by
  let v : ℂ := ↑(Real.sqrt 3)
  have hu : v^2 = 3 := by unfold v; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hv : (-v)^2 = 3 := by rw [neg_sq,hu]
  have ne : zeta v ≠ zeta (-v) := by
    intro e
    have t : v = 0 := by unfold zeta at e; linear_combination e
    rw [t] at hu
    norm_num at hu
  have e := cross_dvd hx.1 hy.1
  apply sub_eq_zero.mp
  apply three_roots ne (zeta_ne_alpha hu) (zeta_ne_alpha hv)
    ((pow_dvd_pow_of_dvd (roots_zeta hu) k).trans e)
    ((pow_dvd_pow_of_dvd (roots_zeta hv) k).trans e) (cross_dvd hx.2 hy.2)
  exact (natDegree_sub_le _ _).trans_lt (max_lt
    ((natDegree_mul_le).trans_lt (by omega)) ((natDegree_mul_le).trans_lt (by omega)))

theorem companion {A B F G : ℂ[X]} (ha : A ≠ 0) (hb : B.natDegree ≤ A.natDegree)
    (he : A*G = B*F) : G.natDegree ≤ F.natDegree := by
  by_cases hg : G = 0
  · simp [hg]
  have h := natDegree_mul_le (p:=B) (q:=F)
  rw [← he,natDegree_mul ha hg] at h
  omega

end
end OMA.A274721.Interpolation.Prefix
