import EvenRel
open Finset OMA.S_oeis_a268298
namespace A268298


lemma even_rel_digit {p k s v j : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (hs : 1 ≤ s) (hv : 3^(k+1)=1+p^s*v) (hj : j ≤ 2*s) (hu : 3^(k+1) ≤ p^(2*s-j)+1)
    (hi : inner p (2*s-2) (3^(k+1)) 1 * (1-(p:ℤ)) ≡ (p:ℤ)^s [ZMOD (p:ℤ)^(s+j+1)])
    (he : a (3^k*p^(2*s))=1) : v+1 ≡ p [MOD p^(j+1)] := by
  have hr := inner_endpoint (r:=2*s-2) hp hp3 hp2 (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ 2*s)])
  rw [Nat.sub_add_cancel (by omega : 2 ≤ 2*s)] at hr
  rw [hr.2] at hi
  have ht : 1 < 3^(k+1) := one_lt_pow₀ (by decide : 1 < 3) (by omega)
  have h := (even_rel_endpoint hp ht hv hj hu).mul_right (1-(p:ℤ))
  rw [mul_right_comm] at h
  have hh := (hi.mul_right (v:ℤ)).symm.trans h
  rw [add_assoc s,pow_add _ s,show -((p:ℤ)^s)*(1-p)=(p:ℤ)^s*(p-1) by ring] at hh
  have hp0 := hp.pos
  have hh' := (Int.ModEq.mul_left_cancel' (by positivity : (p:ℤ)^s ≠ 0) hh).add_right 1
  rw [sub_add_cancel] at hh'
  exact_mod_cast hh'

