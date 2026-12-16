import NegInterior
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_edge {p r : ℕ} (hr : 2≤r) (hp : p.Prime) (hp4 : p%4=3)
    (hf : p+1 < 3*2^r) :
    (2:ℤ)^(r-1) ∣ boundary 2 r 3 p + F (2^r) (3*p) := by
  have hk : 4 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0<2) hr
  have hh := hp.two_le
  have hk' : 4 < p*2^r := by nlinarith
  have ha : 2 < 3*p*2^r := by rw [mul_assoc];omega
  rw [boundary,prime_anti hp (fun f g => G (3*g*2^r) f - G (f*2^r) (3*g)),
    one_mul,mul_one,G_unit ha,G_F hh hf,G_F (by decide : 1<3) hk',G,B,
    if_neg (by omega : 3*p ≠ 1),if_neg (by omega : 2^r ≠ 1)]
  rw [show 0 - (F (2^r) (3*p) - F (3*p) (2^r) - 0 + 0) +
      (F (3*2^r) p - F (p*2^r) 3) + F (2^r) (3*p) =
      F (3*p) (2^r) + (F (3*2^r) p - F (p*2^r) 3) by ring]
  rw [show r-1=r-2+1 by omega]
  have hd : 2^(2+(r-2)) ∣ 2^r := by rw [Nat.add_sub_cancel' hr]
  exact dvd_add (choose_back Nat.prime_two hd (by omega) (by norm_num;omega))
    (dvd_sub (choose_front Nat.prime_two (dvd_mul_of_dvd_right hd 3) (by omega) hh
      (by norm_num;omega)) (choose_front Nat.prime_two (dvd_mul_of_dvd_right hd p)
        (by omega) (by decide) (by decide)))

