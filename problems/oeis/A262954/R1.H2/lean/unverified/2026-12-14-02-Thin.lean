import Zero
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {c v q : ℕ}
open SquareSlice

theorem seven_plain (hv : sevens v) (c : ℕ) : plain c v := by
  intro p hp hd
  have := hv p hp hd
  unfold valid
  split <;> omega

theorem square_sevens (hv : v%2=1) (h : plain 2 v) (hs : sigma 1 (v^2)=1) :
    sevens v := by
  obtain ⟨w,hw,hh⟩ := plain_of_one (modtwo hv _) hs
  have : v=w := Nat.pow_left_injective (by decide : 2 ≠ 0) hw
  subst w
  intro p hp hd
  have := h p hp hd
  have := hh p hp hd
  simp only [valid, if_true, show ¬(2:ℕ)=1 by decide,if_false] at *
  have := odd_dvd hv hd
  omega

theorem seven_delta (hv : sevens v) (ho : v%2=1) (hm : m%8=1) :
    delta (m*v^2)=delta m := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases he : v=1
    · simp [he]
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd he
    have h7 := hv q hq hd
    obtain ⟨r,rfl⟩ := hd
    have hr : r%2=1 := odd_dvd ho (dvd_mul_left ..)
    have hl : r<q*r := by nlinarith [hq.two_le, show 0<r by omega]
    have hh : (m*(q*r)^2)%8=1 := by rw [Nat.mul_mod,hm,sqmod ho]
    rw [show m*(q*r)^2=q*(q*(m*r^2)) by ring] at hh ⊢
    rw [other_rec hq (by omega) hh,if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ hq.pos,
      usign,if_neg (by omega),one_mul]
    exact ih r hl (fun p hp hd => hv p hp (hd.trans (dvd_mul_left ..))) hr

theorem delta_prime (hp : p.Prime) (h : p%8=1) : delta p=2*eps p := by
  simpa [hp.not_dvd_one, delta_one] using one_rec hp h (m:=1) rfl

theorem two_other (hm : m%8=1) (hs : sigma 2 m=2) (ht : sigma 1 m ≤ 2) :
    ∃ p v : ℕ, p.Prime ∧ p%8=1 ∧ sevens v ∧ m=p*v^2 ∧ sigma 1 m=2 ∧ delta m=2*eps p := by
  obtain ⟨p,v,hp,_,hv,rfl⟩ := two_shape (by omega : m%2=1) hs
  obtain ⟨h₁,ho⟩ := two_mod hm
  have hd : ¬p ∣ v^2 := fun h => hv p hp (hp.dvd_of_dvd_pow h) (.inl h₁)
  have he := sigma_powers hp (by omega) hd (modtwo ho _) 1 1
  norm_num [s,valid,h₁] at he
  have hn := sigma_nonneg (.inl rfl) (modtwo ho 2)
  have hh : sigma 1 (v^2) ≠ 0 := by
    simpa using split_times_sq (c:=1) (k:=1) (v:=v)
      (fun p hp h => (hp.not_dvd_one h).elim) (by rw [one_mul,modtwo ho])
  have hv' := square_sevens ho hv (by omega)
  exact ⟨p,v,hp,h₁,hv',rfl,by omega,(seven_delta hv' ho h₁).trans (delta_prime hp h₁)⟩

theorem pair_values (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (h₁ : valid c p)
    (h₂ : valid c q) (hv : v%2=1) (ht : plain c v) {k : ℕ} (h₃ : ¬valid k p) :
    sigma c (p*q*v^2)=4 ∧ sigma k (p*q*v^2)=0 := by
  constructor
  · simpa using mixed_value hp hq hne h₁ h₂ hv ht 1
  · have hpo : p%2=1 := by unfold valid at h₁; split at h₁ <;> omega
    have hqo : q%2=1 := by unfold valid at h₂; split at h₂ <;> omega
    have hd : ¬p ∣ q*v^2 := by
      intro h
      rcases hp.dvd_mul.mp h with h|h
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
      exact ht _ hp (hp.dvd_of_dvd_pow h) h₁
    rw [mul_assoc]
    simpa using zero_odd hp h₃ hpo (show (q*v^2)%2=1 by rw [Nat.mul_mod,hqo,modtwo hv]) hd
      (by decide : 1%2=1)

end A262954.Twist
