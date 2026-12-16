import DyTransfer
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_den_three {p s : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp13 : 12<p)
    (hs : 3 ≤ s) (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) :
    3*p ≤ 2^(2*s) ∧ exactTwo (3*(p:ℤ)-1) (s-1) := by
  have hu : 3*p ≤ 2^(2*s)+1 := le_of_not_gt fun h =>
    dy_middle_exclusion hp (by omega) hs h h3 he
  have hm := dy_mod_three s
  have hu' : 3*p ≤ 2^(2*s) := by omega
  refine ⟨hu',?_⟩
  have hb := dy_transfer_three hp hp8 hp13 (by omega) h3 he
  have hh := dy_edge (by omega : 2 ≤ 2*s) hp (by omega) (by omega)
  have hf := exactTwo_bump hb ((pow_dvd_pow _ (by omega : s+1+1 ≤ 2*s-1)).trans hh)
  have h := rel_front Nat.prime_two (by decide : 0<1) (by decide : 2^0 ∣ 1)
    (by omega : 1 < 3*p) (2*s)
  rw [one_mul,Nat.div_eq_of_lt (by omega : 3*p-2<2^(2*s)),Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow,Nat.cast_ofNat,show F (1-1) (0+1)=1 by decide,one_mul] at h
  apply exactTwo_div hf
  rw [show s+1+(s-1)=2*s by omega]
  exact exactTwo_rel h (exactTwo_neg.mpr (exactTwo_pow _))

lemma dy_den_upper {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 3 ≤ s)
    (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) : p+1 < 3*2^(2*s) := by
  have hk : 64 ≤ 2^(2*s) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6≤2*s)
  by_contra! h
  have hc := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).pow_left (2*s)
  have hn := dy_no_next hp hc hk (by omega) h3 he
  have hn1 : p+1≠3*2^(2*s) := fun h => hn (dvd_of_eq h)
  have hn2 : p≠3*2^(2*s) := fun h => h3 (by rw [h,mul_assoc];exact dvd_mul_right _ _)
  exact large_even_four (k:=0) hp (by omega : 0 < 2^(2*s))
    (pow_dvd_pow 2 (by omega : 2≤2*s)) (by rwa [mul_comm]) (by norm_num;omega)
    (by simpa [mul_comm] using he)

