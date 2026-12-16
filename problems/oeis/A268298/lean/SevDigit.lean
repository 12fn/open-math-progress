import SevLower
open Finset OMA.S_oeis_a268298
namespace A268298


theorem seventh_fifth_digit {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hl : 2*p^5<3*3^(k+1)) (hu : 2*3^(k+1)<3*p^5)
    (he : a (3^k*p^7)=1) :
    9 ∣ 3*((p^7+1)/3^(k+1)) + (if p^5<3^(k+1) then p-2 else 0) := by
  have hp' := (seventh_restriction hp hp3 he).1
  have hc := seventh_class hp hp3 he
  have hc' : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
  have ha := sev_initial hp hp' hl he
  obtain ⟨z,hz,hf⟩ := rear_top (d:=p^7) (k:=k)
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at hf
  have ht : (3:ℤ)^(k+1) ≠ 0 := by positivity
  split
  next h =>
    have hb := sev_upper hp hp' h hu he
    have h0 := sev_alg ht hc' (Int.modEq_iff_dvd.mp hc'.symm) ha hb hz hf
    rw [show (p:ℤ)-2=↑(p-2:ℕ) by omega] at h0
    exact_mod_cast h0
  next h =>
    have hne : 3^(k+1) ≠ p^5 := by
      intro hx
      have hd := dvd_pow_self p (by decide : 5 ≠ 0)
      rw [← hx] at hd
      exact hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
    have hb := sev_lower hp hp' (lt_of_le_of_ne (le_of_not_gt h) hne) hc
    exact_mod_cast sev_alg ht hc' (dvd_zero _) ha hb hz hf

