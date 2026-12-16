import TestD
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

variable {K : Type*} [Field K] (φ : GaussianInt →+* K)

theorem projective (hc : Short n c) (ht : (2:K) ≠ 0) :
    φ c ≠ 0 ∨ φ (star c) ≠ 0 := by
  by_contra! e
  have hd : star (J^n*c) - J^n*c = 2*I := by
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_star,
      Zsqrtd.im_star,hc.1] <;> norm_num [I]
  have he := congrArg φ hd
  rw [map_sub,star_mul,map_mul,map_mul,e.1,e.2,zero_mul,mul_zero,sub_zero,
    map_mul,map_ofNat] at he
  have hi := (mul_eq_zero.mp he.symm).resolve_left ht
  have hs := congrArg φ (show I * I = -1 by decide)
  simp [hi] at hs

theorem homogeneous_top (hz : φ c = 0) (P : GaussianInt[X]) (d : ℕ) :
    φ (integralEval P d c) = φ (P.coeff d) * φ (star c)^d := by
  rw [integralEval,map_sum,Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
  · simp
  · intro i hi hne
    have := Finset.mem_range.mp hi
    rw [map_mul,map_pow,hz,zero_pow (by omega : d-i ≠ 0),mul_zero]

theorem survives (hc : Short n c) (ht : (2:K) ≠ 0) (hn : 1 < n)
    (hp : Small n d P) (htop : φ (P.coeff d) ≠ 0) : φ c ≠ 0 := by
  intro hz
  have e := homogeneous_top φ hz P d
  rw [vanishes hc hn hp.1 hp.2,map_zero] at e
  exact (mul_ne_zero htop (pow_ne_zero _ ((projective φ hc ht).resolve_left (by simp [hz])))) e.symm

theorem vanishes_mod (hc : Short n c) (hn : 1 < n)
    (hp : Small n d P) (hz : φ c ≠ 0) :
    (P.map φ).eval (φ (star c) / φ c) = 0 := by
  have e := map_integralEval φ hp.1 hz
  rw [vanishes hc hn hp.1 hp.2,map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ hz)

theorem char17 [CharP K 17] (hc : Short n c) :
    φ c ≠ 0 ∧ φ (star c) ≠ 0 := by
  have e := congrArg φ (Zsqrtd.norm_eq_mul_conj c)
  rw [map_intCast,map_mul] at e
  suffices hne : φ c * φ (star c) ≠ 0 from (mul_ne_zero_iff.mp hne)
  rw [← e,Ne,CharP.intCast_eq_zero_iff]
  intro hd
  exact hc.2.1 (Int.natAbs_dvd_natAbs.mpr hd)

def mod17 : GaussianInt →+* ZMod 17 :=
  Zsqrtd.lift (d := -1) ⟨-4, by decide⟩

end
end OMA.A274721.Interpolation.SmallPoly
