import DyLimit
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_middle {p s : ℕ} (hp : p.Prime) (hp4 : p%4=3) (hs : 3 ≤ s)
    (hl : 2^(2*s)+1<3*p) (hu : p+1<3*2^(2*s))
    (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) :
    2^(2*(s-1)) ∣ p+1 := by
  have hb := dy_edge (by omega : 2 ≤ 2*s) hp hp4 hu
  have h0 : F (2^(2*s)) (3*p)=0 := by
    simp [F,Nat.choose_eq_zero_of_lt (by omega : 2^(2*s)<3*p-1)]
  rw [h0,add_zero,show 2*s-1=s+(s-1) by omega] at hb
  apply dy_digits hp hp4 h3 he (by omega) hb
  have hh : 2^(2*s) = 2^(2*(s-1)-2)*16 := by
    rw [show (16:ℕ)=2^4 by decide,← pow_add,show 2*(s-1)-2+4=2*s by omega]
  omega

theorem dy_middle_exclusion {p s : ℕ} (hp : p.Prime) (hp4 : p%4=3) (hs : 3 ≤ s)
    (hl : 2^(2*s)+1<3*p) (h3 : ¬3 ∣ p*2^(2*s)) :
    a (p*2^(2*s)) ≠ 1 := by
  intro he
  have hk : 64 ≤ 2^(2*s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ 2*s)
  have hc := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).pow_left (2*s)
  have hn := dy_no_next hp hc hk hl h3 he
  have hu : p+1<3*2^(2*s) := by
    by_contra! h
    have hn1 : p+1≠3*2^(2*s) := fun h => hn (dvd_of_eq h)
    have hn2 : p≠3*2^(2*s) := fun h => h3 (by rw [h,mul_assoc];exact dvd_mul_right _ _)
    exact large_even_four (k:=0) hp (by omega : 0 < 2^(2*s))
      (pow_dvd_pow 2 (by omega : 2≤2*s)) (by rwa [mul_comm]) (by norm_num;omega)
      (by simpa [mul_comm] using he)
  obtain ⟨d,hd⟩ := dy_middle hp hp4 hs hl hu h3 he
  have hr : 2*s=2*(s-1)+2 := by omega
  have hh := dy_coeff hp hk (by rw [hr,pow_add,mul_comm];rfl) (dy_mod_three (s-1)) hl hu hn hd
  have hh' : d=5 ∨ d=8 ∨ d=11 := by
    rcases hh with h|h|rfl|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact (dy_nine (a:=2^(s-1)) hp (by exact Nat.one_le_pow _ _ (by decide))
        (by rw [← pow_mul,mul_comm (s-1),mul_comm 9];exact hd)).elim
    · exact .inr (.inr h)
  rw [hr] at he
  by_cases hs3 : s=3
  · subst s
    apply dy_six hp _ he
    norm_num at hd
    omega
  exact dy_rate_test hp rfl
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6 ≤ 2*(s-1))) hh' (hd.trans (mul_comm _ _)) he

