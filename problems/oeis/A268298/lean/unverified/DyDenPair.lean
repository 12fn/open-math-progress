import DyDen
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_den_pair {p s : ℕ} (hp : p.Prime) (hp4 : p%4=1) (hs : 3 ≤ s)
    (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) :
    exactTwo (F (3*2^(2*s)) p + F (3*p) (2^(2*s))) s := by
  have hb := dy_transfer_one hp hp4 (by omega) h3 he
  have hh := hp.two_le
  have hk : 64 ≤ 2^(2*s) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6≤2*s)
  have hu := dy_den_upper hp (by omega) hs h3 he
  have hk' : 4 < p*2^(2*s) := by nlinarith
  have ha : 2 < 3*p*2^(2*s) := by rw [mul_assoc];omega
  rw [boundary,prime_anti hp (fun f g => G (3*g*2^(2*s)) f - G (f*2^(2*s)) (3*g)),
    one_mul,mul_one,G_unit ha,G_F hh hu,G_F (by decide : 1<3) hk',G,B,
    if_neg (by omega : 3*p ≠ 1),if_neg (by omega : 2^(2*s) ≠ 1)] at hb
  have hd : 2^(2+s) ∣ 2^(2*s) := pow_dvd_pow _ (by omega)
  have h1 := choose_front Nat.prime_two hd (by omega) (by omega : 1<3*p)
    (by norm_num;omega)
  have h2 := choose_front Nat.prime_two (dvd_mul_of_dvd_right hd p)
    (by omega) (by decide : 1<3) (by decide)
  apply exactTwo_move hb
  rw [Int.modEq_iff_dvd]
  convert! dvd_add h1 h2 using 1
  ring

lemma dy_den_first {p s : ℕ} (hp : p.Prime) (hp8 : p%8=1) (hs : 3 ≤ s)
    (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) :
    exactTwo (F (3*2^(2*s)) p) s := by
  have hh := hp.two_le
  have hb := dy_den_pair hp (by omega) hs h3 he
  have hd : 2^(3+s) ∣ 2^(2*s) := pow_dvd_pow _ (by omega)
  have ht := choose_back Nat.prime_two hd (by positivity) (y:=3*p) (by norm_num;omega)
  exact exactTwo_move hb (Int.modEq_iff_dvd.mpr (by rw [sub_add_cancel_left];simpa using ht))

lemma dy_den_second {p s : ℕ} (hp : p.Prime) (hp8 : p%8=5) (hs : 3 ≤ s)
    (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) :
    exactTwo (F (3*p) (2^(2*s))) s := by
  have hb := dy_den_pair hp (by omega) hs h3 he
  have hd : 2^(3+s) ∣ 2^(2*s) := pow_dvd_pow _ (by omega)
  have ht := choose_front Nat.prime_two (dvd_mul_of_dvd_right hd 3) (by positivity) hp.one_lt
    (by norm_num;omega)
  exact exactTwo_move hb (Int.modEq_iff_dvd.mpr (by rw [sub_add_cancel_right];simpa using ht))

