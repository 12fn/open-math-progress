import PrP
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def exponentLB (n l p k D : ℕ) :=
  max (if k ≤ p ∧ D ≤ p then min p (l-p-distN n (2*p)) else 0)
    (if p ≤ k then l-distN n (3*p)-2*(k-p)-D else 0)

def productLB (n l k D : ℕ) : ℕ :=
  ∏ p ∈ primes n l, p ^ exponentLB n l p k D

theorem exponent_le (n l p k D : ℕ) :
    exponentLB n l p k D ≤ fullGain n l p k D := by
  unfold exponentLB fullGain
  apply max_le_max
  · split <;> first | exact gain_lower _ _ _ | exact le_rfl
  · split <;> first | exact period_lower _ _ _ _ _ | exact le_rfl

theorem product_le (n l k D : ℕ) : productLB n l k D ≤ factor n l k D := by
  apply Finset.prod_le_prod' 
  intro p h
  have hp := (Finset.mem_filter.mp h).2.1
  exact Nat.pow_le_pow_right hp.pos (exponent_le n l p k D)

theorem needed (e : Exception n)
    (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc : 2*l+2 ≤ 2*k+D) :
    ∃ f : Col l ↪ Row k D, (17:ℝ)^fee (selected f).card * (productLB n l k D:ℝ) *
      (Real.sqrt 17 ^ n)^(selected f).card ≤ bound n f := by
  by_contra! h
  refine no_exception e.1 (l:=l) (k:=k) (D:=D) ⟨hl,hln,hk,hd,hc,?_⟩ e
  intro f
  apply (h f).trans_le
  have b : (productLB n l k D:ℝ) ≤ factor n l k D := by exact_mod_cast product_le n l k D
  gcongr

end
end OMA.A274721.Interpolation.PrimeFactor
