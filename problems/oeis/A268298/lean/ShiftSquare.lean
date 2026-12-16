import WeightPeriod
open Finset OMA.S_oeis_a268298
namespace A268298

lemma null_at_square {p k b : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hc : p ≡ 2 [MOD 3]) (hb : 0 < b)
    (ht : 3^(k+1) < p^b) (hl : 2*p^b<3*3^(k+1)) :
    (3:ℤ) ∣ F (3^(k+1)*p^2-1) (p^b-1) := by
  have hp0 : 0 < p := by omega
  have hv := Nat.le_of_dvd (by positivity : 0 < p^b) (dvd_pow_self p hb.ne')
  have hq : p^b-2 < 2*3^(k+1) := by omega
  have hf : (p^b-2)/3^(k+1)=1 := by
    have ho' := odd_step ((by decide : Odd 3).pow) ho.pow ht
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hh := lucas_minus_power Nat.prime_three (by decide) (by positivity : 0 < p^2) (p^b-2) (k+1)
  rw [mul_comm (p^2),show p^b-2+1=p^b-1 by omega,hf] at hh
  apply hh.dvd_iff.mpr
  have hx := (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ p^2)).mp
    (show 1 ≡ p^2 [MOD 3] from ((hc.pow 2).trans (by decide : 2^2 ≡ 1 [MOD 3])).symm)
  simp only [F,Nat.add_sub_cancel,Nat.choose_one_right,pow_one,neg_mul,one_mul,dvd_neg]
  exact_mod_cast hx

lemma weight_top_twelve {p k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (ht : p^12 < 3^(k+1)) (hu : 3^(k+1)<p^14)
    (hz : p^12 ≤ 3^k ∨ 2*3^k+1 < p^12) : a (3^k*p^14) ≠ 1 := by
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  have ho := hp.odd_of_ne_two (by omega)
  have hto : Odd (3^(k+1)) := (by decide : Odd 3).pow
  apply weight_period (w:=0) (u:=2) (L:=6) hp (by omega) ho (by decide) h1 h2
    rfl (.inl rfl) (by decide) ht hz
  · intro i hi hi'
    rw [show i=14 by omega,Nat.sub_self,pow_zero,mul_one]
    exact odd_step hto ho.pow hu
  intro i hi hi'
  rcases (by omega : i=13 ∨ i=14) with rfl|rfl
  · left
    apply odd_step ho.pow (hto.mul ho.pow)
    rw [show 14-13=1 by decide,pow_one,pow_succ p 12]
    exact Nat.mul_lt_mul_of_pos_right ht hp.pos
  exact .inr (fun h => (by decide : ¬3 ∣ 2^14+1)
    ((((hc.pow 14).add_right 1).dvd_iff (dvd_refl _)).mp h))
