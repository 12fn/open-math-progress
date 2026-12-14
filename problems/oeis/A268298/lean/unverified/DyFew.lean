import DyShort
open Finset OMA.S_oeis_a268298
namespace A268298


def dyFew (p r : ℕ) : Prop :=
  let P := 3*(p*2^r)
  fastPart P (3*p) r - fastPart P 1 r + (fastPart P 3 r - fastPart P p r) ≠ 0

lemma dy_few {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0<r) (hh : dyFew p r) :
    a (p*2^r) ≠ 1 := by
  have ho := hp.odd_of_ne_two (by omega)
  have ht := chain_prime hp (by omega) (by omega) 0 r
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at ht
  rw [chain_value (by decide) ((by decide : Odd 3).mul ho) hr
      (show 3*(p*2^r) = 1*(3*p)*2^r by ring),
    chain_value ho (by decide) hr (show 3*(p*2^r) = p*3*2^r by ring)] at ht
  unfold chainPart at ht
  simp only [dyFew,fastPart,fastSum_eq,fastMag_eq] at hh
  exact sub_ne_zero.mp (ht ▸ hh : a (p*2^r)-1≠0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma dy_few_calc : dyFew 47 10 ∧ dyFew 79 8 ∧ dyFew 7 6 := by
  unfold dyFew
  decide +kernel

