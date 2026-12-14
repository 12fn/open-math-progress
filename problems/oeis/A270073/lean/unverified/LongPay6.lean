import LongCost6
namespace FourSquareRefinement.LongSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}

open Real
lemma pay {C k T Q J Y n : ℝ} (hn : 0≤n)
    (hQ : 0<Q) (hJ : 0<J) (h₁ : k≤Q) (h₂ : k*(8*Y*J)≤n)
    (h₃ : C≤n*Q)
    (ht : k*(Q*J*|T|)≤(n*Q+C)*J+k*(n*J)+k*(Q*J*(8*Y*J))) :
    k*|T|≤4*n := by
  apply le_of_mul_le_mul_left _ (mul_pos hQ hJ)
  linarith only [ht,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hn hJ.le),
    mul_le_mul_of_nonneg_right h₂ (mul_pos hQ hJ).le,mul_le_mul_of_nonneg_right h₃ hJ.le]

variable {d r : ℕ}
lemma shift_cost (h : L^(d+6)≤N) (hk : 8*scale L≤L) :
    scale L*(8*(L^(d+4):ℕ)*(L:ℝ))≤N := by
  push_cast
  rw [show scale L*(8*(L:ℝ)^(d+4)*L)=8*scale L*((L:ℝ)^(d+4)*L) by ring]
  apply (mul_le_mul_of_nonneg_right hk (by positivity : 0≤(L:ℝ)^(d+4)*L)).trans
  rw [mul_comm,← pow_succ,← pow_succ]
  exact_mod_cast h

lemma main_cost {P : Finset ℕ} {C : ℝ} (hl : 0<L) (h : L^(d+6)≤N)
    (hj : L^(d+1)≤P.card) (hk : C≤(L:ℝ)) :
    C*(L:ℝ)^(2*d+2)≤N*(P.card:ℝ) := by
  apply (mul_le_mul_of_nonneg_right hk (by positivity : 0≤(L:ℝ)^(2*d+2))).trans
  exact_mod_cast (calc
    L*L^(2*d+2) = L^(2*d+3) := (pow_succ' _ _).symm
    _ ≤ L^((d+6)+(d+1)) := Nat.pow_le_pow_right hl (by omega)
    _ = L^(d+6)*L^(d+1) := pow_add _ _ _
    _ ≤ N*P.card := Nat.mul_le_mul h hj)
end FourSquareRefinement.LongSum
