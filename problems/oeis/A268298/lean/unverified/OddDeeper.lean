import SemiMix
open Finset OMA.S_oeis_a268298
namespace A268298

lemma D_pred {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    D x y = F (x-1) y * (x:ℤ) := by
  rw [F_shift_id hx hy,D,F,Nat.add_sub_cancel]
  have he := pow_succ (-1:ℤ) (y-1)
  rw [Nat.sub_add_cancel hy] at he
  rw [he];ring

lemma F_deeper {p x y a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hx : p^a ∣ x) (hy : p^b ∣ y) (hx0 : 0 < x) (hy0 : 0 < y)
    (hm : b ≤ a) (hu : y ≤ p^(a-b+1)) : F x y ≡ ↑x [ZMOD (p:ℤ)^(a+b)] := by
  apply (F_D_mod hp ha hb hx hy hx0 hy0).trans
  rw [D_pred hx0 hy0]
  have h : F (x-1) y ≡ 1 [ZMOD (p:ℤ)^b] := by
    have h' := alt_many (d:=x-1) (b:=a-b+1) (m:=b-1) (i:=y-1) hp
      (by rwa [Nat.sub_add_cancel hx0,show a-b+1+(b-1)=a by omega]) (by omega)
    rwa [Nat.sub_add_cancel hb] at h'
  rw [Int.modEq_iff_dvd,show (x:ℤ)-F (x-1) y*x=x*(1-F (x-1) y) by ring,pow_add]
  exact mul_dvd_mul (by exact_mod_cast hx) h.dvd

lemma F_deeper_hi {p t a b : ℕ} (hp : p.Prime) (ho : Odd p) (ha : 0 < a)
    (hb : 0 < b) (ht : 0 < t) (hl : a ≤ b) :
    F (t*p^a) (p^b) ≡ (p:ℤ)^b * ↑(t.choose (p^(b-a)))
      [ZMOD (p:ℤ)^(min a 2+b)] := by
  have hp0 := hp.pos
  apply ((F_D_mod hp ha hb (dvd_mul_left (p^a) t) (dvd_refl (p^b))
    (by positivity) (by positivity)).of_dvd (pow_dvd_pow _ (by omega : min a 2+b ≤ a+b))).trans
  have hev : Even (p^b-1) := by obtain ⟨v,hv⟩ := ho.pow (n:=b);exact ⟨v,by omega⟩
  have h := choose_twodigit_pow hp t (p^(b-a)) a
  rw [← pow_add,Nat.sub_add_cancel hl] at h
  rw [D,hev.neg_one_pow,one_mul,Nat.cast_pow,add_comm (min a 2),pow_add]
  exact (h.of_dvd (pow_dvd_pow _ (min_le_right a 2))).mul_left'
#print axioms F_deeper_hi
