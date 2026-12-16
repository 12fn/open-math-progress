import OddLowEnd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma dy_coeff_odd {K D p d : ℕ} (hp : p.Prime) (_hk : 64 ≤ K)
    (ha : K=4*D) (hb : D%3=2) (hl : K+1 < 3*p) (hu : p+1<3*K)
    (hne : ¬p+1 ∣ 3*K) (he : p+1=D*d) :
    d=7 ∨ d=9 ∨ d=10 := by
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
    | exact ⟨3,by omega⟩ | exact ⟨4,by omega⟩ | exact ⟨2,by omega⟩)

lemma dy_middle_odd {p s : ℕ} (hp : p.Prime) (hp8 : p%8=7) (hs : 3 ≤ s)
    (hl : 2^((2*s+1))+1<3*p) (hu : p+1<3*2^((2*s+1)))
    (h3 : ¬3 ∣ p*2^((2*s+1))) (he : a (p*2^((2*s+1)))=1) :
    2^((2*(s-1)+1)) ∣ p+1 := by
  have hb := dy_edge (by omega : 2 ≤ (2*s+1)) hp (by omega) hu
  have h0 : F (2^((2*s+1))) (3*p)=0 := by
    simp [F,Nat.choose_eq_zero_of_lt (by omega : 2^((2*s+1))<3*p-1)]
  rw [h0,add_zero,show (2*s+1)-1=s+(s-1)+1 by omega] at hb
  apply dy_digits_odd hp hp8 h3 he (by omega) hb
  have hh : 2^((2*s+1)) = 2^(2*(s-1)-1)*16 := by
    rw [show (16:ℕ)=2^4 by decide,← pow_add,show 2*(s-1)-1+4=(2*s+1) by omega]
  omega

theorem dy_middle_odd_exclusion {p s : ℕ} (hp : p.Prime) (hp8 : p%8=7) (hs : 3 ≤ s)
    (hl : 2^((2*s+1))+1<3*p) (h3 : ¬3 ∣ p*2^((2*s+1))) :
    a (p*2^((2*s+1))) ≠ 1 := by
  intro he
  have hk : 64 ≤ 2^((2*s+1)) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ (2*s+1))
  have hc := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).pow_left ((2*s+1))
  have hn := dy_no_next hp hc hk hl h3 he
  have hu : p+1<3*2^((2*s+1)) := by
    by_contra! h
    have hn1 : p+1≠3*2^((2*s+1)) := fun h => hn (dvd_of_eq h)
    have hn2 : p≠3*2^((2*s+1)) := fun h => h3 (by rw [h,mul_assoc];exact dvd_mul_right _ _)
    exact large_even_four (k:=0) hp (by omega : 0 < 2^((2*s+1)))
      (pow_dvd_pow 2 (by omega : 2≤(2*s+1))) (by rwa [mul_comm]) (by norm_num;omega)
      (by simpa [mul_comm] using he)
  obtain ⟨d,hd⟩ := dy_middle_odd hp hp8 hs hl hu h3 he
  have hr : (2*s+1)=(2*(s-1)+1)+2 := by omega
  have hh := dy_coeff_odd hp hk (by rw [hr,pow_add,mul_comm];rfl) (dy_mod_odd (s-1)) hl hu hn hd

  rw [hr] at he
  by_cases hs3 : s=3
  · subst s
    apply odd_few_7_223 hp _ he
    norm_num at hd
    omega
  exact dy_odd_test hp rfl
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7 ≤ 2*(s-1)+1)) hh (hd.trans (mul_comm _ _)) he
