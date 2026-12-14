import TgBound
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tg_far {p t q : ℤ} (ht : 256≤t) (h : t+2≤p)
    (hl : 2*p<q+1-t*p) (hu : 2*(q+1-t*p)<5*p)
    (hc : q ∣ (p-t)*(p+t-1)*(t*p-1)+(p-1)*(t-1)) :
    t≤96*(p-t)^4 := by
  refine tg_bound (s:=1) (S:=t+p-1) (q:=q) (.inl rfl) rfl rfl
    (by ring) ?_ ht (by omega) hl hu
  convert! dvd_sub (dvd_mul_right q ((p-t)*(p+t-1)+1)) hc using 1
  ring

lemma tg_mid {p t q : ℤ} (hp : 256≤p) (h : p+2≤t)
    (hl : 2*t<t*p+1-q) (hu : 2*(t*p+1-q)<5*t)
    (hc : q ∣ (p-t)*(p+t-1)*(t*p+1)+(p-1)*(t-1)) :
    p≤96*(t-p)^4 := by
  refine tg_bound (s:= -1) (S:=p+t-1) (q:=q) (.inr rfl) rfl rfl
    (by ring) ?_ hp (by omega) hl hu
  convert! dvd_sub (dvd_mul_right q (1-(t-p)*(p+t-1))) hc using 1
  ring

theorem semiprime_gap {p q k t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p<q) (hp' : 256≤p) (ht : t=3^(k+1)) (ht' : 256≤t) (htq : t<q)
    (he : a (3^k*(p*q))=1) :
    min p t≤96*(Nat.dist p t)^4 := by
  have ho := hp.odd_of_ne_two (by omega)
  have ho' : Odd t := ht.symm ▸ (show Odd (3:ℕ) by decide).pow
  rw [Nat.odd_iff] at ho ho'
  have hh := semiprime_tight hp hq hpq hp' (ht ▸ ht') he
  dsimp only at hh
  rw [←ht] at hh
  rcases hh with ⟨h,_,hl,hu⟩|⟨h,_,hl,hu⟩|⟨h,_⟩
  · have hc := variable_cubic hp hq (by omega) (by omega) hpq k ht (by omega) he
    have hf := tg_far (by omega) (by omega) (by omega) (by omega) hc
    rw [min_eq_right h.le,Nat.dist_eq_sub_of_le_right h.le]
    exact_mod_cast (by rw [Nat.cast_sub h.le];exact hf : (t:ℤ)≤96*((↑(p-t):ℤ))^4)
  · have h5 : 5*t<t*p+1 := Nat.lt_succ_of_le (by rw [mul_comm];exact Nat.mul_le_mul_left _ (by omega))
    have hc := variable_plus hp hq (by omega) (by omega) hpq k ht htq (by omega) (by omega) he
    have hf := tg_mid (by omega) (by omega) (by omega) (by omega) hc
    rw [min_eq_left h.le,Nat.dist_eq_sub_of_le h.le]
    exact_mod_cast (by rw [Nat.cast_sub h.le];exact hf : (p:ℤ)≤96*((↑(t-p):ℤ))^4)
  omega
