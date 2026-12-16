import OddSeed
open Finset OMA.S_oeis_a268298
namespace A268298

theorem inner_odd_second {p t s : ℕ} (hp : p.Prime) (ho : Odd p) (ht : p < t)
    (hs : 2 ≤ s) :
    inner p (2*s-1) t 1 ≡ (p:ℤ)^(s+1)*oddCoeff p t [ZMOD (p:ℤ)^(s+3)] := by
  induction s, hs using Nat.le_induction with
  | base => exact odd_seed hp ho ht
  | succ s hs ih =>
    rw [show 2*(s+1)-1=2*s-1+2 by omega]
    have hh := inner_lift hp (by omega : 0 < t) (by decide : 0 < 1) (2*s-1)
    apply (hh.of_dvd (pow_dvd_pow _ (by omega : s+1+3 ≤ 2*s-1+3))).trans
    have h := ih.mul_right' (c := (p:ℤ))
    rw [← pow_succ,mul_right_comm ((p:ℤ)^(s+1)),← pow_succ] at h
    exact h

lemma odd_endpoint_second {p t s : ℕ} (hp : p.Prime) (ht : p < t) (hs : 2 ≤ s)
    (hn : ¬p^(s-1) ∣ t-1) : (p:ℤ)^(s+3) ∣ F (p^(2*s+1)) t := by
  have hp0 := hp.pos
  apply dvd_mul_of_dvd_right
  have h := prime_split_aux hp (s-1) (s+2) (t-1) ((p^(2*s+1)).choose (t-1)) hn (by
    rw [show s-1+(s+2)=2*s+1 by omega]
    have hd := Nat.add_one_mul_choose_eq (p^(2*s+1)-1) (t-2)
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hp0),show t-2+1=t-1 by omega] at hd
    rw [mul_comm (t-1),← hd]
    exact dvd_mul_right _ _)
  exact_mod_cast h

theorem odd_second {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (hs : 2 ≤ s) (hn : ¬p^(s-1) ∣ 3^(k+1)-1) (he : a (3^k*p^(2*s+1))=1) :
    (p:ℤ)^2 ∣ oddCoeff p (3^(k+1)) := by
  have ht := (pure_odd_obstruction hp hp3 hp2 (by omega : 0 < s) he).1
  have hh := inner_odd_second hp (hp.odd_of_ne_two hp2) ht hs
  have hi := (inner_endpoint (r:=2*s-1) hp hp3 hp2 (k:=k)
    (by rwa [show 2*s-1+2=2*s+1 by omega])).2
  rw [show 2*s-1+2=2*s+1 by omega] at hi
  rw [hi] at hh
  have h := hh.dvd_iff.mp (odd_endpoint_second hp ht hs hn)
  rw [show s+3=s+1+2 by omega,pow_add,mul_dvd_mul_iff_left
    (by have := hp.pos;positivity : (p:ℤ)^(s+1) ≠ 0)] at h
  exact h
#print axioms odd_second
