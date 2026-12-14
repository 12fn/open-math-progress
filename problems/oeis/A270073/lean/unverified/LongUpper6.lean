import LongStep6
namespace FourSquareRefinement.LongSum
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] {p m W : ℕ}


lemma numeric {r s : ℕ} (hp : 2000000000000≤ m) (hr : r=m/1000000000000)
    (hl : p≤(m+1)^2)
    (hs : s*(2*r-1)≤ p*r+10000000000*r^2+1000000000*((p-1)/2)) :
    2*s≤ p+1000000000000000000000000*m := by
  have he : 1000000000000*r≤ m ∧ m≤2000000000000*r ∧ 2≤ r := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<2*r-1 by omega)
  rw [mul_assoc,Nat.mul_sub (p+1000000000000000000000000*m),mul_one]
  apply Nat.le_sub_of_add_le
  have hn : p≤(2000000000001*r)^2 := hl.trans (Nat.pow_le_pow_left (by omega) _)
  nlinarith [show 2*((p-1)/2)≤ p by omega,
    Nat.mul_le_mul_right m he.2.2,Nat.mul_le_mul_right r he.1,Nat.mul_le_mul_right r he.2.1]

variable [CharP F p]
lemma upper (hc : Fintype.card F=p) (hp : 2000000000000≤ m) (hm : m^2≤ p) (hl : p≤(m+1)^2)
    {g : F[X]} (hg : g.eval 0≠0) (hf : (X*g).natDegree≤1000000000)
    (S : Finset F) (hx : ∀ x∈S, (X*g).eval x≠0 ∧ ((X*g).eval x)^((p-1)/2)=1) :
    2*S.card≤ p+1000000000000000000000000*m := by
  let r := m/1000000000000
  obtain ⟨hd,hs⟩ := params (p:=m) (r:=r) (by unfold r;omega) (by unfold r;omega)
  apply numeric hp (r:=r) rfl hl
  apply point_count hc (CharP.cast_eq_zero F p) _ _ hd
    (by unfold r;omega) _ hg hf S hx
  · omega
  · omega
  unfold r;have : m≤ p := (Nat.le_self_pow (by decide : 2≠0) m).trans hm
  omega

end FourSquareRefinement.LongSum
