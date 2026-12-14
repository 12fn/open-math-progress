import DySmall
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_no_next {K p : ℕ} (hp : p.Prime) (hK : K.Coprime p)
    (hk : 64 ≤ K) (hl : K+1 < 3*p) (h3 : ¬3 ∣ p*K) (he : a (p*K)=1) :
    ¬p+1 ∣ 3*K := by
  intro hd
  have ho := hp.odd_of_ne_two (by omega)
  have hv : p+1 ∣ K ∨ 3 ∣ p+1 := by
    by_cases hh : 3 ∣ p+1
    · exact .inr hh
    exact .inl ((Nat.prime_three.coprime_iff_not_dvd.mpr hh).symm.dvd_of_dvd_mul_left hd)
  have hh := sign_next_prime (k:=0) (r:=1) hp ho hK (by decide)
    (by simpa [mul_comm] using h3) (by simpa [mul_comm] using he)
    (by simpa using hd) (by simpa using hv)
  norm_num at hh
  have hp' : 20 < p := by omega
  nlinarith [Nat.mul_le_mul_left p (show 20 ≤ p-1 by omega)]

lemma dy_mod_three (s : ℕ) : 2^(2*s) % 3 = 1 := by
  have h := (show 2^2 ≡ 1 [MOD 3] by decide).pow s
  rw [← pow_mul,one_pow] at h
  exact h

lemma dy_coeff {K D p d : ℕ} (hp : p.Prime) (hk : 64 ≤ K)
    (ha : K=4*D) (hb : D%3=1) (hl : K+1 < 3*p) (hu : p+1<3*K)
    (hne : ¬p+1 ∣ 3*K) (he : p+1=D*d) :
    d=5 ∨ d=8 ∨ d=9 ∨ d=11 := by
  have h3 : ¬3 ∣ p := fun h => (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h)
  have hd : 2≤d := by
    by_contra! h
    have hh := Nat.mul_le_mul_left D (show d≤1 by omega)
    omega
  have hd' : d<12 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left D h
    omega
  interval_cases d <;> first | omega | (exfalso;apply hne;first
    | exact ⟨6,by omega⟩ | exact ⟨4,by omega⟩ | exact ⟨2,by omega⟩)

