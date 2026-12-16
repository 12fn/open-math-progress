import NearPower
open Finset OMA.S_oeis_a268298
namespace A268298

lemma even_first_excluded {p k s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 2 ≤ s)
    (hv : 3^(k+1)=1+p^s*(p-1)) : a (3^k*p^(2*s)) ≠ 1 := by
  have hp0 := hp.pos
  have he : 3^(k+1)+p^s = 1+p^s*p := by
    rw [hv,add_assoc,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp0]
  rcases Nat.even_or_odd s with ⟨m,hm⟩|⟨m,hm⟩
  · have h2 : p^2 ≡ 1 [MOD 3] := by
      rcases three_classes hp (by omega) with h|h <;> exact (h.pow 2).trans (by decide)
    have h1 : p^s ≡ 1 [MOD 3] := by
      rw [hm,← two_mul,pow_mul];simpa only [one_pow] using h2.pow m
    have ht := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 3 (by omega : k+1 ≠ 0))
    have hh := (ht.add h1).symm
    rw [he] at hh
    have hv' := hh.trans ((h1.mul_right p).add_left 1)
    have h3 : 3 ∣ p := by rw [Nat.ModEq] at hv';rw [Nat.dvd_iff_mod_eq_zero];omega
    exact ((by omega : p ≠ 3) ((hp.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)).symm).elim
  have hm0 : 0 < m := by omega
  have hm1 : p ≤ p^m := Nat.le_of_dvd (by positivity) (dvd_pow_self _ hm0.ne')
  have hs1 : p ≤ p^s := Nat.le_of_dvd (by positivity) (dvd_pow_self _ (by omega))
  have he' : 3^(k+1)*p^m+p^(s+m) = p^m+p^(s+m+1) := by
    rw [pow_succ p (s+m),pow_add p s m]
    linear_combination (norm := ring) (p^m)*he
  have hh : p^m+2*p ≤ p^(s+m) := by rw [pow_add];nlinarith
  rw [show 2*s=s+m+1+m by omega]
  exact near_left hp hp5 (by omega) (by omega)

theorem even_bound {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 2 ≤ s)
    (ha : a (3^k*p^(2*s))=1) :
    1+p^s*(2*p-1) ≤ 3^(k+1) := by
  have hp2 : p ≠ 2 := by
    intro h;subst p;exact cofactor_power_two k (2*s-1) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)])
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp2
    omega
  obtain ⟨v,hv,hv0,_,z,hz⟩ := pure_even_obstruction hp hp3 hp2 (by omega : 0 < s) ha
  have hz2 : 2 ≤ z := by
    by_contra! hn
    interval_cases z
    · rw [mul_zero] at hz;omega
    rw [mul_one] at hz
    exact even_first_excluded hp hp5 hs (by rwa [show p-1=v by omega]) ha
  rw [hv]
  have := Nat.mul_le_mul_left p hz2
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
#print axioms even_bound
