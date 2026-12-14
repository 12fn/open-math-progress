import DyThSeed
open Finset OMA.S_oeis_a268298
namespace A268298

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
