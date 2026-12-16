import TestC
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def SmallAt (n d : ℕ) (P : GaussianInt[X]) (h : ℕ) : Prop :=
  (d.choose h : ℝ) * size n d P < 2^h * (Real.sqrt 17 ^ n)^(d-h)

theorem SmallAt.deriv (ha : SmallAt n d P h) (hd : P.natDegree ≤ d) (hh : h ≤ d) :
    Small n (d-h) (hasseDeriv h P) := by
  refine ⟨(natDegree_hasseDeriv_le P h).trans (Nat.sub_le_sub_right hd h),?_⟩
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^h by positivity)
  rw [size,hasse_map,commute]
  exact (weight_deriv _ _ hh).trans_lt ha

theorem multiplicity (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hs : ∀ h < m, SmallAt n d P h) :
    (X - C (beta c)) ^ m ∣ (P.map ι) := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro i hi
  have hi' := (hs i hi).deriv hd (by omega)
  rw [taylor_coeff,← hasse_map]
  exact vanishes_complex hc hn hi'.1 hi'.2

theorem ordinary_deriv (ha : SmallAt n d P 1) (hd : P.natDegree ≤ d) (hh : 1 ≤ d) :
    Small n (d-1) (derivative P) := by
  rw [← hasseDeriv_one]
  exact ha.deriv hd hh

open OMA.S_oeis_a274721

theorem from_derivative (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d P, 1 ≤ d ∧ Small n d P ∧ SmallAt n d P 1 ∧
      IsCoprime (P.map ι) (derivative (P.map ι))) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  apply from_pair
  intro n hn
  obtain ⟨d,P,hd,hp,ha,cop⟩ := cover n hn
  refine ⟨d,d-1,P,derivative P,hp,ordinary_deriv ha hp.1 hd,?_⟩
  rwa [← hasseDeriv_one,hasse_map,hasseDeriv_one]

end
end OMA.A274721.Interpolation.SmallPoly
