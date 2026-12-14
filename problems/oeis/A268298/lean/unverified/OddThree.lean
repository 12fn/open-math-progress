import OddSeven
open Finset OMA.S_oeis_a268298
namespace A268298

lemma dy_odd_delta {p : ℕ} (hp8 : p%8=3) :
    twoDelta p 1 2 ≡ 2 [ZMOD 4] := by
  have hh : 2^(2+3) ∣ (p-3)*2^2 := by norm_num;omega
  have h1 := choose_shift_pow (n:=3*2^2) Nat.prime_two hh
    (by decide : 3*2^1 ≤ 2^3) (by decide)
  have h2 := choose_shift_pow (n:=3*3*2^2) Nat.prime_two (dvd_mul_of_dvd_right hh 3)
    (by decide : 2^1 ≤ 2^3) (by decide)
  rw [show (p-3)*2^2+3*2^2=p*2^2 by omega] at h1
  rw [show 3*((p-3)*2^2)+3*3*2^2=3*p*2^2 by omega] at h2
  apply ((h1.mul_left 3).sub h2).trans
  decide +kernel

lemma dy_odd_last {p : ℕ} (hp8 : p%8=3) :
    twoDelta p 2 1 ≡ 0 [ZMOD 2] := by
  have h1 := two_choose_scale 3 (p*2^1) 2
  have h2 := two_choose_scale 1 (3*p*2^1) 2
  rw [Nat.choose_one_right] at h2
  apply (((h1.trans two_parity).mul_left 3).sub h2).trans
  rw [if_neg (by norm_num;omega : ¬p*2^1/2^2%4=3)]
  simp only [Int.ModEq]
  norm_num
  omega

lemma dy_odd_seed {p : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp7 : 7 ≤ p) :
    exactTwo (interior 2 1 3 p) 2 := by
  have hh := dy_interior (u:=1) hp (by omega)
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_self,Nat.sub_zero] at hh
  have h1 := (dy_odd_delta hp8).mul_left' (c:=2)
  have h2 := (dy_odd_last hp8).mul_left' (c:=4)
  have hm : interior 2 1 3 p ≡ 4 [ZMOD 8] := hh.trans (h1.add h2)
  exact exactTwo_move (by unfold exactTwo;decide) hm.symm

lemma dy_odd_transfer {p s : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp7 : 7 ≤ p)
    (hs : 1 ≤ s) (h3 : ¬3 ∣ p*2^(2*s+1)) (he : a (p*2^(2*s+1))=1) :
    exactTwo (boundary 2 (2*s+1) 3 p) (s+1) := by
  have hh := dy_transfer (k:=0) (u:=1) (i:=s-1) (hp.odd_of_ne_two (by omega)) h3
    (by simpa using he) (by omega) (dy_odd_seed hp hp8 hp7)
  rwa [show 1+1+(s-1)=s+1 by omega] at hh

lemma dy_odd_bound {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    (h3 : ¬3 ∣ p*2^r) (he : a (p*2^r)=1) : p < 3*2^r := by
  have hn : p≠3*2^r := fun h => h3 (by rw [h,mul_assoc];exact dvd_mul_right _ _)
  by_contra! h
  exact large_even_four (k:=0) hp (by positivity : 0 < 2^r)
    (pow_dvd_pow 2 hr) (by rwa [mul_comm]) (by norm_num;omega)
    (by simpa [mul_comm] using he)

lemma dy_odd_den {p s : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp7 : 7 ≤ p)
    (hs : 2 ≤ s) (h3 : ¬3 ∣ p*2^(2*s+1)) (he : a (p*2^(2*s+1))=1) :
    3*p ≤ 2^(2*s+1)+1 ∧ exactTwo (3*(p:ℤ)-1) s := by
  have hb := dy_odd_transfer hp hp8 hp7 (by omega) h3 he
  have hu := dy_odd_bound hp (by omega) h3 he
  have hk : 8 ∣ 2^(2*s+1) := pow_dvd_pow 2 (by omega : 3 ≤ 2*s+1)
  have hh := dy_edge (by omega : 2 ≤ 2*s+1) hp (by omega) (by omega)
  have hf := exactTwo_bump hb ((pow_dvd_pow _ (by omega : s+1+1 ≤ 2*s+1-1)).trans hh)
  have hu' : 3*p ≤ 2^(2*s+1)+1 := by
    by_contra! hh'
    have hz : F (2^(2*s+1)) (3*p)=0 := by
      simp [F,Nat.choose_eq_zero_of_lt (by omega : 2^(2*s+1)<3*p-1)]
    exact hf.2 (hz ▸ dvd_zero _)
  refine ⟨hu',?_⟩
  have h := rel_front Nat.prime_two (by decide : 0<1) (by decide : 2^0 ∣ 1)
    (by omega : 1 < 3*p) (2*s+1)
  rw [one_mul,Nat.div_eq_of_lt (by omega : 3*p-2<2^(2*s+1)),Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow,Nat.cast_ofNat,show F (1-1) (0+1)=1 by decide,one_mul] at h
  apply exactTwo_div hf
  rw [show s+1+s=2*s+1 by omega]
  exact exactTwo_rel h (exactTwo_neg.mpr (exactTwo_pow _))
