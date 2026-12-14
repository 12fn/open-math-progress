import OddSeed
open Finset OMA.S_oeis_a268298
namespace A268298

lemma dy_odd_transfer {p s : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp7 : 7 ≤ p)
    (hs : 1 ≤ s) (h3 : ¬3 ∣ p*2^(2*s+1)) (he : a (p*2^(2*s+1))=1) :
    exactTwo (boundary 2 (2*s+1) 3 p) (s+1) := by

  have hh : a (3^0*(p*2^(2*s+1))) = 1 := by rw [pow_zero,one_mul];exact he
  have h : 1+2*(s-1)+2=2*s+1 := by omega
  have hi := dy_odd_seed hp hp8 hp7
  have h0 : 3 = (3:ℕ)^(0+1) := by decide
  rw [h0] at hi ⊢
  have hz := dy_transfer (k:=0) (u:=1) (i:=s-1) (hp.odd_of_ne_two (by omega)) h3 hh h hi
  rw [show 1+1+(s-1)=s+1 by omega] at hz
  exact hz
