import blocks
import series

open OMA.S_oeis_a234429
namespace A234429

lemma prime_square_suffix (x j B : ℕ) (hc : x.Coprime 90) (hx : x^2<10^j) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ p^2%10^j=x^2 ∧
      digitSum (x^2)<digitSum (p^2) ∧ digitSum (p^2) ≡ digitSum (x^2) [MOD 9] := by
  have h9 : x.Coprime 9 := hc.of_dvd_right (by decide)
  have h10 : x.Coprime 10 := hc.of_dvd_right (by decide)
  obtain ⟨p,hp,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (B+10^j)
    (q := 9*10^j) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨h9,h10.pow_right j⟩)
  have hm : p^2 ≡ x^2 [MOD 10^j] :=
    Nat.ModEq.of_dvd (dvd_mul_left _ _) (hmod.pow 2)
  rw [Nat.ModEq,Nat.mod_eq_of_lt hx] at hm
  have hsplit := decimal_join (p^2/10^j) (p^2%10^j) j (Nat.mod_lt _ (by positivity))
  rw [Nat.div_add_mod',hm] at hsplit
  have hpos : 0 < p^2/10^j := Nat.div_pos (by nlinarith [Nat.le_self_pow (by decide : 2≠0) p]) (by positivity)
  have hsum := digitSum_pos _ hpos
  have hh : p^2 ≡ x^2 [MOD 9] := Nat.ModEq.of_dvd (dvd_mul_right _ _) (hmod.pow 2)
  exact ⟨p,by omega,hpr,hm,by omega,(Nat.modEq_nine_digits_sum _).symm.trans
    (hh.trans (Nat.modEq_nine_digits_sum _))⟩

theorem attainable_suffix (s B : ℕ) (hs : 13 ≤ s) (hm : s%3=1) :
    ∃ p j : ℕ, B<p ∧ p.Prime ∧ digitSum (p^2%10^j)=s ∧
      s<digitSum (p^2) ∧ digitSum (p^2) ≡ s [MOD 9] := by
  obtain ⟨x,_,hc,he⟩ := rough_square_from_13 s 90 0 hs hm (by decide)
  obtain ⟨p,hB,hp,hsq,hgt,hmod⟩ := prime_square_suffix x (x^2) B hc
    (Nat.lt_pow_self (by decide))
  exact ⟨p,x^2,hB,hp,by rwa [hsq],he ▸ hgt,he ▸ hmod⟩

theorem main_of_suffix_descent
    (h : ∀ p j : ℕ, p.Prime → 13≤digitSum (p^2%10^j) → digitSum (p^2%10^j)%3=1 →
      digitSum (p^2%10^j)<digitSum (p^2) → digitSum (p^2) ≡ digitSum (p^2%10^j) [MOD 9] →
      IsTerm (digitSum (p^2%10^j))) : type_of% @OMA.S_oeis_a234429.main := by
  apply main_of_coverage
  intro s hs hm
  by_cases hl : s<13
  · have : s=10 := by omega
    exact this ▸ ⟨19,by decide,by decide⟩
  obtain ⟨p,j,_,hp,he,hgt,hmod⟩ := attainable_suffix s 0 (by omega) hm
  subst s
  exact h p j hp (by omega) hm hgt hmod
end A234429
