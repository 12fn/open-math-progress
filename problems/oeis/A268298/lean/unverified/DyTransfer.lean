import DySeeds
open Finset OMA.S_oeis_a268298
namespace A268298


theorem dy_transfer {k r u L i : ℕ} (hL : Odd L) (h3 : ¬3 ∣ L*2^r)
    (he : a (3^k*(L*2^r))=1) (hr : u+2*i+2=r)
    (hi : exactTwo (interior 2 u (3^(k+1)) L) (u+1)) :
    exactTwo (boundary 2 r (3^(k+1)) L) (u+1+i) := by
  subst r
  have hh := boundary_obstruction (h:=u) (i:=i) Nat.prime_two (Nat.coprime_two_right.mpr hL)
    hL.pos h3 he
  rw [show u+2+i=u+1+i+1 by omega,Nat.cast_ofNat] at hh
  exact exactTwo_bump (exactTwo_scale hi i rfl) hh

lemma dy_transfer_one {p s : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (hs : 0 < s) (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) :
    exactTwo (boundary 2 (2*s) 3 p) s := by
  have hp2 := hp.two_le
  have hh := dy_transfer (k:=0) (u:=0) (i:=s-1) (hp.odd_of_ne_two (by omega)) h3
    (by simpa using he) (by omega) (dy_seed_one hp hp4 (by omega))
  rwa [show 0+1+(s-1)=s by omega] at hh

lemma dy_transfer_three {p s : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp13 : 12<p)
    (hs : 2 ≤ s) (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) :
    exactTwo (boundary 2 (2*s) 3 p) (s+1) := by
  have hh := dy_transfer (k:=0) (u:=2) (i:=s-2) (hp.odd_of_ne_two (by omega)) h3
    (by simpa using he) (by omega) (dy_seed_three hp hp8 hp13)
  rwa [show 2+1+(s-2)=s+1 by omega] at hh

