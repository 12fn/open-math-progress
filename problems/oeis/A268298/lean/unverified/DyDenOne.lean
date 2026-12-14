import DyDenPair
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_den_one {p s : ℕ} (hp : p.Prime) (hp8 : p%8=1) (hs : 3 ≤ s)
    (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) :
    exactTwo ((p:ℤ)-1) (s + if (p-2)/2^(2*s)=1 then 1 else 0) := by
  have ht := dy_den_first hp hp8 hs h3 he
  have h0 := hp.two_le
  have hu := dy_den_upper hp (by omega) hs h3 he
  have hl := rel_front Nat.prime_two (by decide : 0<3) (by decide : 2^0 ∣ 3)
    hp.one_lt (2*s)
  let J := (p-2)/2^(2*s)
  have hj : J<3 := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^(2*s))).mpr (by omega)
  let b := if J=1 then 1 else 0
  have hf : exactTwo (F (3-1) (J+1)) b := by
    unfold b
    unfold exactTwo;interval_cases J <;> decide
  have h2 : exactTwo (-↑(3*2^(2*s):ℕ)) (2*s) := by
    rw [exactTwo_neg,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    simpa using exactTwo_mul (exactTwo_unit (by decide : ¬(2:ℤ) ∣ 3)) (exactTwo_pow (2*s))
  have h := exactTwo_rel hl (exactTwo_mul hf h2)
  rw [show b+2*s=s+(s+b) by omega] at h
  exact exactTwo_div ht h

def smallTwo (n : ℕ) := if n%2=1 then 0 else if n%4=2 then 1 else if n%8=4 then 2 else 3

lemma dy_den_five {p s : ℕ} (hp : p.Prime) (hp8 : p%8=5) (hs : 3 ≤ s)
    (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) :
    let J := (3*p+1)/2^(2*s)
    1 ≤ J ∧ J ≤ 8 ∧ exactTwo (3*(p:ℤ)+1) (s+smallTwo J) := by
  have ht := dy_den_second hp hp8 hs h3 he
  have hu := dy_den_upper hp (by omega) hs h3 he
  have hl := gen_rel_rear Nat.prime_two (by decide : 0<1) (by decide : 2^0 ∣ 1)
    (3*p) (2*s)
  rw [one_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hl
  let J := (3*p+1)/2^(2*s)
  have hj : J<9 := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^(2*s))).mpr (by omega)
  have hj0 : 1 ≤ J := by
    by_contra! hh
    have hh' := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^(2*s))).mp hh
    have h0 : F (3*p) (2^(2*s))=0 := by
      simp [F,Nat.choose_eq_zero_of_lt (by omega : 3*p<2^(2*s)-1)]
    exact ht.2 (h0 ▸ dvd_zero _)
  have hf : exactTwo (F J (1+1)) (smallTwo J) := by unfold exactTwo;interval_cases J <;> decide
  have h := exactTwo_rel hl (exactTwo_mul hf (exactTwo_neg.mpr (exactTwo_pow (2*s))))
  rw [show smallTwo J+2*s=s+(s+smallTwo J) by omega] at h
  exact ⟨hj0,Nat.le_of_lt_succ hj,exactTwo_div ht h⟩

