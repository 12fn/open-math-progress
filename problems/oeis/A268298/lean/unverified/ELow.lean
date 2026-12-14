import EHigh
open Finset OMA.S_oeis_a268298
namespace A268298


lemma central_even_small {p a b : ℕ} (hp : p.Prime) (ho : Odd p) (hab : b+2 ≤ a) :
    (p:ℤ)^b * ↑((p^a).choose (p^b)) ≡ (p:ℤ)^a [ZMOD (p:ℤ)^(a+3)] := by
  have hp0 := hp.pos
  have ha : 0 < p^a := by positivity
  have hb : 0 < p^b := by positivity
  have hm := alt_many (d:=p^a-1) (i:=p^b-1) (b:=b) (m:=2) hp
    (by rw [Nat.sub_add_cancel ha];exact pow_dvd_pow _ hab) (by omega)
  have hev : Even (p^b-1) := by obtain ⟨v,hv⟩ := ho.pow (n:=b);exact ⟨v,by omega⟩
  rw [hev.neg_one_pow,one_mul] at hm
  have h := Nat.add_one_mul_choose_eq (p^a-1) (p^b-1)
  rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at h
  have hx := hm.mul_left' (c:=(p:ℤ)^a)
  rw [mul_one,← pow_add] at hx
  convert! hx using 1
  exact_mod_cast (by rw [mul_comm];exact h.symm :
    p^b * (p^a).choose (p^b) = p^a * (p^a-1).choose (p^b-1))

