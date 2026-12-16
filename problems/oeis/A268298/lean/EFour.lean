import ELow
open Finset OMA.S_oeis_a268298
namespace A268298

lemma even_fourth_seed {p t : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : p^7 < t) (hd : p^7 ∣ t-1) :
    inner p 12 t 1 ≡ (p:ℤ)^7*(1+p+p^2+p^3) [ZMOD (p:ℤ)^11] := by
  have hp0 := hp.pos
  have ht0 : 0 < t := by omega
  have lo (a b : ℕ) (ha : 11 ≤ a) (hb : 0 < b) :
      G (t*p^a) (p^b) ≡ 0 [ZMOD (p:ℤ)^11] :=
    G_both hp (by decide) (dvd_mul_of_dvd_right (pow_dvd_pow _ ha) _)
      (dvd_pow_self _ hb.ne') (by positivity) (by positivity)
  have hi (a b : ℕ) (ha : 0 < a) (hb : 11 ≤ b) :
      G (t*p^a) (p^b) ≡ 0 [ZMOD (p:ℤ)^11] := by
    rw [G_swap]
    simpa only [neg_zero] using (G_both hp (by decide : 0 < 11) (pow_dvd_pow p hb)
      (dvd_mul_of_dvd_right (dvd_pow_self p ha.ne') t) (by positivity) (by positivity)).neg
  have h1 := lo 13 1 (by decide) (by decide)
  have h2 := h1.add (lo 12 2 (by decide) (by decide))
  have h3 := h2.add (lo 11 3 (by decide) (by decide))
  have h4 := h3.add ((central_even_approx (a:=10) (b:=4) (s:=7) (d:=4) hp ho (by decide) (by decide) ht hd (by decide) (by decide) (by decide)).trans ((central_even_small hp ho (by decide : 4+2 ≤ 10)).of_dvd (pow_dvd_pow _ (by decide : 7+4 ≤ 10+3))))
  have h5 := h4.add ((central_even_approx (a:=9) (b:=5) (s:=7) (d:=4) hp ho (by decide) (by decide) ht hd (by decide) (by decide) (by decide)).trans ((central_even_small hp ho (by decide : 5+2 ≤ 9)).of_dvd (pow_dvd_pow _ (by decide : 7+4 ≤ 9+3))))
  have h6 := h5.add ((central_even_approx (a:=8) (b:=6) (s:=7) (d:=4) hp ho (by decide) (by decide) ht hd (by decide) (by decide) (by decide)).trans ((central_even_small hp ho (by decide : 6+2 ≤ 8)).of_dvd (pow_dvd_pow _ (by decide : 7+4 ≤ 8+3))))
  have h7 := h6.add (central_even_approx (a:=7) (b:=7) (s:=7) (d:=4) hp ho (by decide) (by decide) ht hd (by decide) (by decide) (by decide))
  have h8 := h7.add (central_even_approx (a:=6) (b:=8) (s:=7) (d:=4) hp ho (by decide) (by decide) ht hd (by decide) (by decide) (by decide))
  have h9 := h8.add (central_even_approx (a:=5) (b:=9) (s:=7) (d:=4) hp ho (by decide) (by decide) ht hd (by decide) (by decide) (by decide))
  have h10 := h9.add (central_even_approx (a:=4) (b:=10) (s:=7) (d:=4) hp ho (by decide) (by decide) ht hd (by decide) (by decide) (by decide))
  have h11 := h10.add (hi 3 11 (by decide) (by decide))
  have h12 := h11.add (hi 2 12 (by decide) (by decide))
  have h13 := h12.add (hi 1 13 (by decide) (by decide))

  simp only [inner,sum_range_succ,sum_range_zero,zero_add,one_mul]
  rw [Nat.choose_self,Nat.choose_eq_zero_of_lt (pow_lt_pow_right₀ hp.one_lt (by decide : 6 < 8)),
    Nat.choose_eq_zero_of_lt (pow_lt_pow_right₀ hp.one_lt (by decide : 5 < 9)),
    Nat.choose_eq_zero_of_lt (pow_lt_pow_right₀ hp.one_lt (by decide : 4 < 10))] at h13
  convert! h13 using 1
  push_cast
  ring
lemma even_fourth {p t s : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : p^7 < t) (hd : p^7 ∣ t-1) (hs : 7 ≤ s) :
    inner p (2*s-2) t 1 ≡ (p:ℤ)^s*(1+p+p^2+p^3) [ZMOD (p:ℤ)^(s+4)] := by
  induction s, hs using Nat.le_induction with
  | base => exact even_fourth_seed hp ho ht hd
  | succ s hs ih =>
    rw [show 2*(s+1)-2=2*s-2+2 by omega]
    have hh := inner_lift hp (by omega : 0 < t) (by decide : 0 < 1) (2*s-2)
    apply (hh.of_dvd (pow_dvd_pow _ (by omega : s+1+4 ≤ 2*s-2+3))).trans
    have h := ih.mul_right' (c := (p:ℤ))
    rw [← pow_succ,mul_right_comm ((p:ℤ)^s),← pow_succ] at h
    exact h

