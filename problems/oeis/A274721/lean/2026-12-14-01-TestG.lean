import TestF
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

variable {K : Type*} [Field K] {q : ℕ} {x : K} {Q : K[X]}

theorem residue_sum (hv : X^q - C (x^q) ∣ Q) (r : ℕ) :
    ∑ j ∈ Finset.range (Q.natDegree+1),
      (if (j : ZMod q) = (r : ZMod q) then Q.coeff j * x^j else 0) = 0 := by
  classical
  let f : K →+* AddMonoidAlgebra K (ZMod q) := AddMonoidAlgebra.singleZeroRingHom
  let y : AddMonoidAlgebra K (ZMod q) := AddMonoidAlgebra.single 1 x
  have he (j : ℕ) : y^j = AddMonoidAlgebra.single (j : ZMod q) (x^j) := by
    rw [show y = AddMonoidAlgebra.single (1 : ZMod q) x from rfl,
      AddMonoidAlgebra.single_pow,nsmul_eq_mul,mul_one]
  have hf (z : K) : f z = AddMonoidAlgebra.single 0 z := rfl
  have hd := map_dvd (eval₂RingHom f y) hv
  rw [map_sub,map_pow,show eval₂RingHom f y X = y from eval₂_X _ _,
    show eval₂RingHom f y (C (x^q)) = f (x^q) from eval₂_C _ _,he,ZMod.natCast_self,hf,sub_self,
    zero_dvd_iff] at hd
  change eval₂ f y Q = 0 at hd
  rw [eval₂_eq_sum_range] at hd
  have hh := congrArg (fun a : AddMonoidAlgebra K (ZMod q) => a.coeff (r : ZMod q)) hd
  simp only [he,hf,AddMonoidAlgebra.single_mul_single,zero_add,
    AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply] at hh
  exact hh

end
end OMA.A274721.Interpolation.SmallPoly
