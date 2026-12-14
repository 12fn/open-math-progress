import RationalCost6
namespace FourSquareRefinement.RationalSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

open Real
lemma pay {k T Q J Y n : ℝ} (hn : 0≤n)
    (hQ : 0<Q) (hJ : 0<J) (h₁ : k≤Q) (h₂ : k*(8*Y*J)≤n)
    (h₃ : (10000+32^64)*k^64*J^32≤n*Q)
    (ht : k*(Q*J*|T|)≤(n*Q+(10000+32^64)*k^64*J^32)*J+k*(n*J)+k*(Q*J*(8*Y*J))) :
    k*|T|≤4*n := by
  apply le_of_mul_le_mul_left _ (mul_pos hQ hJ)
  linarith only [ht,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hn hJ.le),
    mul_le_mul_of_nonneg_right h₂ (mul_pos hQ hJ).le,mul_le_mul_of_nonneg_right h₃ hJ.le]

lemma pay_shift (hl : 8≤L) (h : L^136≤N) (hk : amp L≤L) :
    amp L*(8*(L^126:ℕ)*(L^8:ℕ))≤N := by
  push_cast
  have hv : (8:ℝ)≤L := by exact_mod_cast hl
  calc
    _ ≤ (L:ℝ)*(L*L^126*L^8) := by gcongr
    _ = (L:ℝ)^136 := by ring
    _ ≤ _ := by exact_mod_cast h

set_option maxRecDepth 5000 in
lemma pay_cost (hl : 0<L) (h : L^136≤N) (hj : L^123≤P.card)
    (hk : (10000+32^64)*amp L^64≤(L:ℝ)) :
    (10000+32^64)*amp L^64*((L^8:ℕ):ℝ)^32≤N*(P.card:ℝ) := by
  apply (mul_le_mul_of_nonneg_right hk (by positivity : 0≤((L^8:ℕ):ℝ)^32)).trans
  exact_mod_cast (calc
    L*(L^8)^32 = L^257 := by rw [← pow_mul,pow_succ' _ 256]
    _ ≤ L^259 := Nat.pow_le_pow_right hl (by decide)
    _ = L^136*L^123 := by rw [← pow_add]
    _ ≤ N*P.card := Nat.mul_le_mul h hj)

end FourSquareRefinement.RationalSum
