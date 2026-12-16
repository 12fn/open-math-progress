import WeightFive
open Finset OMA.S_oeis_a268298
namespace A268298

theorem high_period_gap {p k r d a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (hj : d*3^a < r) (hj' : r ≤ 2*(d*3^a)) (he : ¬d*3^a ∣ 2*r)
    (ht : p^(r-1) < 3^(k+1)) (hm : 3^(k+1) < p^r) :
    OMA.S_oeis_a268298.a (3^k*p^r) ≠ 1 := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hr : 0 < r := by omega
  have hh : ¬3^(padicValNat 3 (p^d-1)+a) ∣ p^r+1 := by
    intro h
    apply he
    apply (three_period hp.one_lt h3 hd hd1 hd2 (by omega : 0 < 2*r)).mp
    rw [two_mul,pow_add p]
    have hm := one_lt_pow₀ hp.one_lt hr.ne'
    rw [show p^r*p^r-1=(p^r+1)*(p^r-1) by
      rw [Nat.mul_sub, mul_one,add_mul,one_mul]
      have := Nat.le_mul_of_pos_right (p^r+1) (by omega : 0 < p^r)
      omega]
    exact dvd_mul_of_dvd_left h _
  have hv := three_period (a:=a) hp.one_lt h3 hd hd1 hd2 (by positivity : 0 < d*3^a)
  refine power_unique_three hp hp3 ho (by positivity) hj ht hm (hv.mpr (dvd_refl _))
    hh ?_
  intro i hi hir hij h
  obtain ⟨z,hz⟩ := (three_period hp.one_lt h3 hd hd1 hd2 hi).mp h
  have hz2 : 2 ≤ z := by
    by_contra! h
    interval_cases z <;> simp_all only [mul_zero,mul_one] <;> omega
  have hle := Nat.mul_le_mul_left (d*3^a) hz2
  omega
#print axioms high_period_gap


lemma small_odd_high : ∀ p : Fin 14, p.val.Prime → 5 ≤ p.val →
    ∀ i : Fin 18, ∀ s : Fin 4, 2 ≤ s.val →
    let t := 3^i.val
    2*p.val^(2*s.val+1)<3*t → t<p.val^(2*s.val+1) →
    ¬p.val ∣ t+t/p.val ∧ ¬p.val^s.val ∣ t-1 := by decide +kernel

lemma pow_odd_high {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (ht : 2*p^(2*s+1)<3*3^(k+1))
    (he : a (3^k*p^(2*s+1))=1) :
    14 ≤ p ∧ 9*p^(2*s) ≤ 3^(k+1) ∧ 3^(k+1)<p^(2*s+1) := by
  have hp2 : p ≠ 2 := by intro h;subst p;exact cofactor_power_two k _ he
  have hp5 : 5 ≤ p := by obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp2;have := hp.two_le;omega
  have hlt : 3^(k+1)<p^(2*s+1) := by
    rw [show 2*s+1=2*s-1+2 by omega] at he ⊢
    exact (inner_endpoint hp hp3 hp2 he).1
  have h14 : 14 ≤ p := by
    by_contra! hn
    have hi : k+1 < 18 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 3) h
      have := (Nat.pow_le_pow_left hn.le (2*s+1)).trans
        (Nat.pow_le_pow_right (by decide : 0 < 14) (by omega : 2*s+1 ≤ 7))
      omega
    obtain ⟨h1,h2⟩ := small_odd_high ⟨p,hn⟩ hp hp5 ⟨k+1,hi⟩ ⟨s,by omega⟩ hs ht hlt
    rcases (pure_odd_obstruction hp hp3 hp2 (by omega : 0 < s) he).2 with h|⟨v,hv,_⟩
    · exact h1 h.1
    exact h2 ⟨v,hv⟩
  exact ⟨h14,by rw [pow_succ p] at ht;have := Nat.mul_le_mul_left (p^(2*s)) h14;omega,hlt⟩

theorem cofactor_fifth_top {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (ht : 2*p^5<3*3^(k+1)) : a (3^k*p^5) ≠ 1 := by
  intro he
  obtain ⟨hp',h9,hm⟩ := pow_odd_high (s:=2) hp hp3 (by decide) (by decide) ht he
  rcases three_classes hp hp3 with hc|hc
  · have h1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
    exact high_period_gap (a:=1) (r:=5) hp hp3 (hp.odd_of_ne_two (by omega))
      (by decide) h1 (fun _ _ => one_dvd _) (by decide) (by decide) (by decide)
      (by change p^4 < _;change 9*p^4 ≤ _ at h9;have := pow_pos hp.pos 4;omega) hm he
  exact weight_test (r:=3) hp hp3 (by omega) h9 ht hc fifthWeight
    (fifth_identity _) fifth_mod fifth_test he

theorem cofactor_seventh_top {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (ht : 2*p^7<3*3^(k+1)) : a (3^k*p^7) ≠ 1 := by
  intro he
  obtain ⟨hp',h9,hm⟩ := pow_odd_high (s:=3) hp hp3 (by decide) (by decide) ht he
  rcases three_classes hp hp3 with hc|hc
  · exact weight_test (r:=5) hp hp3 (by omega) h9 ht hc seventhWeight
      (seventh_identity _) seventh_mod seventh_test he
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  exact high_period_gap (a:=1) (r:=7) hp hp3 (hp.odd_of_ne_two (by omega))
    (by decide) h1 h2 (by decide) (by decide) (by decide)
    (by change p^6 < _;change 9*p^6 ≤ _ at h9;have := pow_pos hp.pos 6;omega) hm he
#print axioms cofactor_fifth_top
#print axioms cofactor_seventh_top
