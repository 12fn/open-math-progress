import Unique
open Finset OMA.S_oeis_a268298
namespace A268298

lemma three_period {p d i a : ℕ} (hp : 1 < p) (hp3 : ¬3 ∣ p) (hd : 0 < d)
    (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n) (hi : 0 < i) :
    3^(padicValNat 3 (p^d-1)+a) ∣ p^i-1 ↔ d*3^a ∣ i := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hh := one_lt_pow₀ hp hd.ne'
  have hb := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
  by_cases h : d ∣ i
  · obtain ⟨z,rfl⟩ := h
    have hz : z ≠ 0 := by intro h;rw [h,mul_zero] at hi;omega
    have hx := one_lt_pow₀ hp hi.ne'
    have hv := padicValNat.pow_sub_pow (by decide : Odd 3) hh hd1
      (fun h' => hp3 (Nat.prime_three.dvd_of_dvd_pow h')) hz
    rw [one_pow,← pow_mul] at hv
    rw [padicValNat_dvd_iff_le (by omega : p^(d*z)-1 ≠ 0),hv,Nat.add_le_add_iff_left,
      mul_dvd_mul_iff_left hd.ne',padicValNat_dvd_iff_le hz]
  · constructor
    · intro hi'
      exact (h (hd2 i ((dvd_pow_self _ (by omega : padicValNat 3 (p^d-1)+a ≠ 0)).trans hi'))).elim
    · intro h'
      exact (h ((dvd_mul_right _ _).trans h')).elim

theorem high_power_gap {p k r d a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (hj : d*3^a < r) (hj' : r ≤ 2*(d*3^a)) (he : ¬3 ∣ p^r+1)
    (ht : p^(r-1) < 3^(k+1)) (hm : 3^(k+1) < p^r) :
    OMA.S_oeis_a268298.a (3^k*p^r) ≠ 1 := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hpos := one_lt_pow₀ hp.one_lt hd.ne'
  have hb := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
  have hv := three_period (a:=a) hp.one_lt h3 hd hd1 hd2 (by positivity : 0 < d*3^a)
  refine power_unique_three hp hp3 ho (by positivity) hj ht hm (hv.mpr (dvd_refl _))
    (fun h => he ((dvd_pow_self _ (by omega : padicValNat 3 (p^d-1)+a ≠ 0)).trans h)) ?_
  intro i hi hir hij h
  obtain ⟨z,hz⟩ := (three_period hp.one_lt h3 hd hd1 hd2 hi).mp h
  have hz2 : 2 ≤ z := by
    by_contra! h
    interval_cases z <;> simp_all only [mul_zero,mul_one] <;> omega
  have hle := Nat.mul_le_mul_left (d*3^a) hz2
  omega
#print axioms high_power_gap

lemma three_two_period {p : ℕ} (hp : 1 < p) (hm : p ≡ 2 [MOD 3]) :
    3 ∣ p^2-1 ∧ ∀ n : ℕ, 3 ∣ p^n-1 → 2 ∣ n := by
  have hh : p^2 ≡ 1 [MOD 3] := (hm.pow 2).trans (by decide)
  constructor
  · exact (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ p^2)).mp hh.symm
  intro n hn
  rcases Nat.even_or_odd n with he|⟨j,hj⟩
  · exact even_iff_two_dvd.mp he
  have hx : p^n ≡ 2 [MOD 3] := by
    rw [hj,pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using (hh.pow j).mul hm
  have hy := (Nat.modEq_iff_dvd' (Nat.one_le_pow n p (by omega))).mpr hn
  exact (by decide : ¬1 ≡ 2 [MOD 3]) (hy.trans hx) |>.elim

lemma three_classes {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) : p ≡ 1 [MOD 3] ∨ p ≡ 2 [MOD 3] := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  rw [Nat.ModEq,Nat.ModEq]
  omega

theorem cofactor_fourth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^4) ≠ 1 := by
  by_cases hp2 : p=2
  · subst p;exact cofactor_power_two k 3
  have ho := hp.odd_of_ne_two hp2
  have hp1 := hp.one_lt
  intro he
  have hm := (inner_endpoint (r:=2) hp hp3 hp2 he).1
  obtain ⟨v,hv,hv0,hvp,hd⟩ := pure_even_obstruction hp hp3 hp2 (by decide : 0 < 2) he
  have ht : p^3 < 3^(k+1) := by
    suffices h : p ≤ v by rw [hv,pow_succ];exact Nat.lt_one_add_iff.mpr (Nat.mul_le_mul_left _ h)
    by_contra! hh
    have hv1 : v+1=p := le_antisymm hh (Nat.le_of_dvd (by omega) hd)
    have h3 : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
    have ht' : 3^(k+1)+p^2 = 1+p^3 := by rw [hv,← hv1];ring
    have hx : p^2 ≡ 1+p^3 [MOD 3] := by
      rw [← ht']
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr h3).symm.add_right (p^2)
    rcases three_classes hp hp3 with hc|hc
    · exact (by decide : ¬1^2 ≡ 1+1^3 [MOD 3])
        (((hc.pow 2).symm.trans hx).trans ((hc.pow 3).add_left 1))
    · exact (by decide : ¬2^2 ≡ 1+2^3 [MOD 3])
        (((hc.pow 2).symm.trans hx).trans ((hc.pow 3).add_left 1))
  rcases three_classes hp hp3 with hc|hc
  · have hd1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp1.le).mp hc.symm
    exact high_power_gap (a:=1) (r:=4) hp hp3 ho (by decide) hd1 (fun n _ => one_dvd n)
      (by decide) (by decide) (fun hh => (by decide : ¬3 ∣ 1^4+1)
        ((((hc.pow 4).add_right 1).dvd_iff (dvd_refl _)).mp hh)) ht hm he
  · obtain ⟨h1,h2⟩ := three_two_period hp1 hc
    exact high_power_gap (a:=0) (r:=4) hp hp3 ho (by decide) h1 h2
      (by decide) (by decide) (fun hh => (by decide : ¬3 ∣ 2^4+1)
        ((((hc.pow 4).add_right 1).dvd_iff (dvd_refl _)).mp hh)) ht hm he
#print axioms cofactor_fourth
