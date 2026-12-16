import RC
namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

theorem decompose_bin (hp : p.Prime) (e t : ℕ) :
    ∃ (a : Fin t → GaussianInt) (U V : GaussianInt[X]),
      (X+1)^e = C (p:GaussianInt)*U +
        (∑ j, a j • ((X+1)^(e%p)*X^(p*j.val) : GaussianInt[X])) + V*X^(p*t) := by
  have hd : (X^t : GaussianInt[X]).degree ≤ (↑t) := by rw [degree_X_pow]
  obtain ⟨a,B,hb⟩ := reduce_powers t _ (X^p) ((X+1)^(e/p)) (monic_X_pow t) hd
  rw [pow_comp,add_comp,X_comp,one_comp,pow_comp,X_comp] at hb
  obtain ⟨Z,hz⟩ := fresh hp X 1
  rw [one_pow] at hz
  have ht : C (p:GaussianInt) ∣ (X+1)^p - (X^p+1) := by
    rw [hz,add_sub_cancel_left]
    exact dvd_mul_right _ _
  obtain ⟨W,hw⟩ := ht.trans (sub_dvd_pow_sub_pow _ _ (e/p))
  have hw' := (sub_eq_iff_eq_add.mp hw)
  refine ⟨a,(X+1)^(e%p)*W,(X+1)^(e%p)*B,?_⟩
  calc
    ((X+1)^e : GaussianInt[X]) = (X+1)^(e%p)*((X+1)^p)^(e/p) := by
      rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ = _ := by
      rw [hw',hb,mul_add,mul_add _ (∑ j, a j • ((X^p)^j.val : GaussianInt[X])),Finset.mul_sum]
      simp only [pow_mul,mul_smul_comm]
      ring

def low (p u j : ℕ) : GaussianInt[X] := (X+1)^u * X^(p*j)

theorem layered_bin (hp : p.Prime) (D e t : ℕ) :
    ∃ (a : Fin t → GaussianInt) (b : Fin (D-p*t) → GaussianInt)
      (U : GaussianInt[X]), ∀ h : Fin D,
      (e.choose h.val : GaussianInt) = (p:GaussianInt) * U.coeff h.val +
        (∑ j, a j * (low p (e%p) j.val).coeff h.val) +
        ∑ j, b j * (if h.val = p*t+j.val then 1 else 0) := by
  obtain ⟨a,U,V,hu⟩ := decompose_bin hp e t
  refine ⟨a,fun j => V.coeff j.val,U,?_⟩
  intro h
  have he := congrArg (fun P : GaussianInt[X] => P.coeff h.val) hu
  have e1 : ((X+1:GaussianInt[X])^e).coeff h.val = (e.choose h.val : GaussianInt) := by
    simpa using coeff_X_add_C_pow (1:GaussianInt) e h.val
  rw [← e1,he]
  simp only [coeff_add,coeff_C_mul,finsetSum_coeff,coeff_smul,smul_eq_mul,low,coeff_mul_X_pow']
  congr 1
  split
  next e =>
    let i : Fin (D-p*t) := ⟨h.val-p*t,by omega⟩
    rw [Finset.sum_eq_single i]
    · rw [if_pos (by dsimp [i]; omega),mul_one]
    · intro j _ hne
      rw [if_neg (by intro hx; apply hne; ext; dsimp [i];omega),mul_zero]
    · simp
  next e =>
    symm
    exact Finset.sum_eq_zero (by intro j _; rw [if_neg (by omega),mul_zero])

end
end OMA.A274721.Interpolation.Layers
