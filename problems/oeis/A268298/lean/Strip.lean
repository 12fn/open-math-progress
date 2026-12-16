import FiveNine
open Finset OMA.S_oeis_a268298
namespace A268298

lemma strip_first {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : p < 3^(k+1)) (hh : 3^(k+1) < 4*p)
    (hd : p ∣ 3^(k+1)+3^(k+1)/p) : 3^(k+1)=2*p-1 := by
  let t := 3^(k+1)
  let j := t/p
  change p < t at ht
  change t < 4*p at hh
  change p ∣ t+j at hd
  have h3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hj : j < 4 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hh
  have hj0 : 0 < j := Nat.div_pos ht.le hp.pos
  have hlow : j*p ≤ t := Nat.div_mul_le_self t p
  have hup : t < (j+1)*p := by rw [mul_comm];exact Nat.lt_mul_div_succ t hp.pos
  have hd' : p ∣ t+j-j*p := Nat.dvd_sub hd (dvd_mul_left p j)
  have h1 := Nat.le_of_dvd (by omega : 0 < t+j-j*p) hd'
  have he : t+j=(j+1)*p := by
    rw [add_mul,one_mul] at hup ⊢
    by_contra h
    have hd'' := Nat.dvd_sub hd' (dvd_refl p)
    have h2 := Nat.le_of_dvd (by omega : 0 < t+j-j*p-p) hd''
    omega
  have hn : ¬3 ∣ p := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm
  change t=2*p-1
  interval_cases j <;> norm_num at he <;> omega

lemma strip_second {p k s v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s)
    (ht : p < 3^(k+1)) (hh : 3^(k+1) < 4*p)
    (he : 3^(k+1)-1=p^s*v) (hd : p ∣ v*(3^(k+1)+3^(k+1)/p)+1) : False := by
  let t := 3^(k+1)
  change p < t at ht
  change t < 4*p at hh
  change t-1=p^s*v at he
  change p ∣ v*(t+t/p)+1 at hd
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at he;omega)
  have hs1 : s=1 := by
    by_contra h
    have h1 := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ s)
    have h2 := Nat.le_mul_of_pos_right (p^s) hv
    have h3 : p^2 < 4*p := by omega
    nlinarith
  rw [hs1,pow_one] at he
  have hv4 : v < 4 := (Nat.mul_lt_mul_left hp.pos).mp (by omega)
  have hv2 : v = 2 := by
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ : Odd t := (show Odd 3 by decide).pow
    interval_cases v <;> omega
  rw [hv2] at he hd
  have hj : t/p=2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hj,show 2*(t+2)+1 = 4*p+7 by omega] at hd
  have hp7 := (Nat.dvd_add_right (dvd_mul_left p 4)).mp hd
  have h7 := ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd p hp7).resolve_left hp.ne_one
  have ht15 : t=15 := by omega
  by_cases hk : k=0
  · simp [t,hk] at ht15
  have h9 : 9 ∣ t := pow_dvd_pow 3 (by omega : 2 ≤ k+1)
  omega

lemma pure_odd_strip {p k s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hs : 0 < s) (hh : 3^(k+1) < 4*p) :
    a (3^k*p^(2*s+1)) ≠ 1 := by
  intro he
  obtain ⟨ht,hd⟩ := pure_odd_obstruction hp (by omega) (by omega) hs he
  rcases hd with ⟨hd,_⟩|⟨v,hv,hv'⟩
  · have h := strip_first hp hp5 ht hh hd
    by_cases hp17 : 17 ≤ p
    · exact prime_wide hp hp17 hs (by omega) (by omega) he
    have hk : k < 3 := by
      by_contra! h3
      have hh : 3^4 ≤ 3^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hp' : ¬p=14 := fun h' => (by decide : ¬Nat.Prime 14) (h' ▸ hp)
    interval_cases k <;> norm_num at h
    · omega
    · have h5 : p=5 := by omega
      subst p
      exact five_nine hs he
    · omega
  · exact strip_second hp hp5 hs ht hh hv hv'

theorem prime_power_strip {p k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hr : 0 < r) (hh : 3^(k+1) < 4*p) :
    a (3^k*p^r) ≠ 1 := by
  by_cases hp2 : p=2
  · subst p;rw [← Nat.sub_add_cancel hr];exact cofactor_power_two k (r-1)
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨x,hx⟩ := hp.odd_of_ne_two hp2
    omega
  rcases Nat.even_or_odd r with ⟨s,hs⟩ | ⟨s,hs⟩
  · rw [hs,← two_mul]
    by_cases h1 : s=1
    · subst s;exact cofactor_prime_square hp hp3 k
    have h2 := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ s)
    exact even_pure hp hp3 (by omega) (by nlinarith)
  · by_cases h1 : s=0
    · rw [hs,h1];simpa using prime_cofactor hp hp3 k
    rw [hs]
    exact pure_odd_strip hp hp5 (by omega) hh

theorem three_prime_power {p r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hr : 0 < r) : a (3*p^r) ≠ 1 := by
  by_cases hp2 : p=2
  · subst p
    rw [← Nat.sub_add_cancel hr]
    simpa using cofactor_power_two 1 (r-1)
  have := hp.two_le
  simpa using prime_power_strip (k := 1) hp hp3 hr (by norm_num;omega)
#print axioms prime_power_strip
#print axioms three_prime_power
