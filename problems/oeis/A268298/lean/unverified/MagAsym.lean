import MagPair
open Finset OMA.S_oeis_a268298
namespace A268298


lemma mag_unequal {P d e : ℕ} (hd : 0 < d) (he : 0 < e) (heq : P=d*e) (hne : d ≠ e) :
    let x := min d e
    x ∣ P ∧ x < P/x ∧ 0 < mag P x ∧ (mag P x:ℤ) ≤ |B d e| ∧ |B d e| ≤ 2*mag P x := by
  have aux {x y : ℕ} (hx : 0 < x) (hxy : x < y) (h : P=x*y) :
      x ∣ P ∧ x < P/x ∧ 0 < mag P x ∧ (mag P x:ℤ) ≤ |B y x| ∧ |B y x| ≤ 2*mag P x := by
    have h1 : 0 < y.choose (x-1) := Nat.choose_pos (by omega)
    rw [mag_prod hx h]
    refine ⟨⟨y,h⟩,by rwa [h,Nat.mul_div_cancel_left _ hx],h1,?_⟩
    rcases eq_or_lt_of_le (show x+1 ≤ y by omega) with rfl|h2
    · rw [B,F,F,Nat.add_sub_cancel,Nat.choose_self,Nat.cast_one,mul_one,
        show (-1:ℤ)^x = (-1:ℤ)^(x-1)*(-1) by rw [← pow_succ,Nat.sub_add_cancel hx],
        ← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by omega)]
      omega
    rw [B,F,F,Nat.choose_eq_zero_of_lt (by omega : x < y-1),Nat.cast_zero,mul_zero,sub_zero,
      abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
    omega
  dsimp only
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le,show B d e = -B e d by unfold B;ring,abs_neg]
    exact aux hd h heq
  rw [min_eq_right h.le]
  exact aux he h (heq.trans (mul_comm _ _))

def magClose (P a b : ℕ) : Prop :=
  0<a ∧ a<b ∧ a ∣ P ∧ b ∣ P ∧ b<P/b ∧ P<18*b^2 ∧
  mag P a ≤ 4*P*mag P b ∧ mag P b ≤ 4*P*mag P a

