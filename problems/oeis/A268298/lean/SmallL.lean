import Prefix
open Finset OMA.S_oeis_a268298
namespace A268298

theorem mixed_later {p k L r b m : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L)
    (ht : 3^(k+1)*L ≤ p^b) (hm : m+1 ≤ r+2) (hm' : 0 < m)
    (hn : ¬ (p:ℤ)^(m+1) ∣ interior p r (3^(k+1)) L) (i : ℕ) (hi : b+m ≤ r+2+i) :
    a (3^k*(L*p^(r+2*i+2))) ≠ 1 := by
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) hp3.symm
  have h3' : ¬3 ∣ L*p^(r+2*i+2) :=
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))
  have h1 := reduce_interior hp hc hL h3' ht (by omega : b+(m+i) ≤ r+2*i+2) (by omega)
  intro he
  rw [he,sub_self] at h1
  apply interior_persist hp (by positivity) L (by omega) hn i
  rw [show m+1+i=m+i+1 by omega]
  exact Int.modEq_zero_iff_dvd.mp h1.symm


lemma prime_anti {L : ℕ} (hp : L.Prime) (H : ℕ → ℕ → ℤ) :
    (∑ z ∈ L.divisorsAntidiagonal, H z.1 z.2) = H 1 L + H L 1 := by
  have h1 := hp.ne_one
  rw [Nat.sum_divisorsAntidiagonal H, hp.divisors]
  simp [h1.symm,Nat.div_self hp.pos]

lemma prime_interior {L : ℕ} (hp : L.Prime) (p r : ℕ) :
    interior p r 3 L = inner p r (3*L) 1 + inner p r 3 L := by
  rw [interior,prime_anti hp (fun f g => inner p r (3*g) f),mul_one]

lemma small_central {L : ℕ} (h : L=5 ∨ L=7) :
    central 3 L = if L=5 then -15 else -84 := by
  have hp : L.Prime := by rcases h with rfl|rfl <;> decide
  rw [central,prime_anti hp (fun f g => D (3*g) f - D f (3*g))]
  rcases h with rfl|rfl <;> decide

lemma seed_small {p L : ℕ} (hp : p.Prime) (hL : L=5 ∨ L=7) (hp5 : 5 ≤ p)
    (hne : p ≠ L) (hu : p ≤ 3*L) :
    ¬(p:ℤ)^3 ∣ interior p 1 3 L := by
  have hpL : L.Prime := by rcases hL with rfl|rfl <;> decide
  have hl : (L=5 ∧ (p=7 ∨ p=11 ∨ p=13)) ∨
      (L=7 ∧ (p=5 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19)) := by
    rcases hL with rfl|rfl <;> interval_cases p <;> first | omega | norm_num at hp
  rw [prime_interior hpL]
  rcases hl with ⟨rfl,(rfl|rfl|rfl)⟩|⟨rfl,(rfl|rfl|rfl|rfl|rfl)⟩ <;>
    simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short] <;> decide +kernel

lemma seeds_dyadic :
    (¬(2:ℤ)^2 ∣ interior 2 0 3 5) ∧ (¬(2:ℤ)^3 ∣ interior 2 1 3 5) ∧
    (¬(2:ℤ)^4 ∣ interior 2 2 3 7) ∧ (¬(2:ℤ)^9 ∣ interior 2 7 3 7) := by
  simp only [prime_interior (by decide : Nat.Prime 5),prime_interior (by decide : Nat.Prime 7),
    inner,sum_range_succ,sum_range_zero,G,B,F,choose_short]
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma dyadic_test :
    (∀ r : Fin 8, coefficient (5*2^r.val) 45 ≠ 1) ∧
    (∀ r : Fin 16, coefficient (7*2^r.val) 830 ≠ 1) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma prime_test : ∀ p : Fin 22, ∀ L : Fin 8, p.val.Prime →
    5 ≤ p.val → (L.val=5 ∨ L.val=7) →
    coefficient (L.val*p.val^2) 400 ≠ 1 ∧ coefficient (L.val*p.val^3) 400 ≠ 1 := by
  decide +kernel

lemma small_checks {p L : ℕ} (hp : p.Prime) (hL : L=5 ∨ L=7) (hp5 : 5 ≤ p)
    (hu : p ≤ 3*L) : a (L*p^2) ≠ 1 ∧ a (L*p^3) ≠ 1 := by
  have hp19 : p ≤ 19 := by
    by_contra! hn
    have hh : p=20 ∨ p=21 := by omega
    rcases hh with rfl|rfl <;> norm_num at hp
  have h1 := Nat.pow_le_pow_left (by omega : p ≤ 19) 3
  have h2 := Nat.pow_le_pow_left (by omega : p ≤ 19) 2
  have h3 : 3*(L*p^3) ≤ 400^2 := by nlinarith [Nat.mul_le_mul (by omega : L ≤ 7) h1]
  have h4 : 3*(L*p^2) ≤ 400^2 := by nlinarith [Nat.mul_le_mul (by omega : L ≤ 7) h2]
  have hL0 : 0 < L := by omega
  rw [coefficient_eq (by positivity) h4, coefficient_eq (by positivity) h3]
  exact prime_test ⟨p,by omega⟩ ⟨L,by omega⟩ hp hp5 hL

theorem five_dyadic (r : ℕ) : a (5*2^r) ≠ 1 := by
  by_cases h : r < 8
  · have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 7)
    rw [coefficient_eq (by positivity) (by omega : 3*(5*2^r) ≤ 45^2)]
    exact dyadic_test.1 ⟨r,h⟩
  rcases Nat.even_or_odd r with ⟨i,hi⟩ | ⟨i,hi⟩
  · have hh := mixed_later (k := 0) (L := 5) (r := 0) (b := 4) (m := 1)
      Nat.prime_two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) seeds_dyadic.1 (i-1) (by omega)
    rw [pow_zero,one_mul,show 0+2*(i-1)+2=r by omega] at hh
    exact hh
  · have hh := mixed_later (k := 0) (L := 5) (r := 1) (b := 4) (m := 2)
      Nat.prime_two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) seeds_dyadic.2.1 (i-1) (by omega)
    rw [pow_zero,one_mul,show 1+2*(i-1)+2=r by omega] at hh
    exact hh

theorem seven_dyadic (r : ℕ) : a (7*2^r) ≠ 1 := by
  by_cases h : r < 16
  · have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 15)
    rw [coefficient_eq (by positivity) (by omega : 3*(7*2^r) ≤ 830^2)]
    exact dyadic_test.2 ⟨r,h⟩
  rcases Nat.even_or_odd r with ⟨i,hi⟩ | ⟨i,hi⟩
  · have hh := mixed_later (k := 0) (L := 7) (r := 2) (b := 5) (m := 3)
      Nat.prime_two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) seeds_dyadic.2.2.1 (i-2) (by omega)
    rw [pow_zero,one_mul,show 2+2*(i-2)+2=r by omega] at hh
    exact hh
  · have hh := mixed_later (k := 0) (L := 7) (r := 7) (b := 5) (m := 8)
      Nat.prime_two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) seeds_dyadic.2.2.2 (i-4) (by omega)
    rw [pow_zero,one_mul,show 7+2*(i-4)+2=r by omega] at hh
    exact hh

lemma small_coprime {p L : ℕ} (hp : p.Prime) (hL : L=5 ∨ L=7)
    (hp5 : 5 ≤ p) (hne : p ≠ L) : L.Coprime p ∧ ¬(p:ℤ) ∣ central 3 L := by
  have hpl : L.Prime := by rcases hL with rfl|rfl <;> decide
  have hn : ¬p ∣ L := fun hd => hne ((hpl.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
  refine ⟨(hp.coprime_iff_not_dvd.mpr hn).symm,?_⟩
  rw [small_central hL]
  rcases hL with rfl|rfl
  · rw [if_pos rfl,dvd_neg]
    have h : ¬p ∣ 15 := by
      rw [show 15=3*5 by decide,hp.dvd_mul]
      exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),hn⟩
    exact_mod_cast h
  · rw [if_neg (by decide),dvd_neg]
    have h : ¬p ∣ 84 := by
      rw [show 84=4*3*7 by decide,hp.dvd_mul,hp.dvd_mul]
      exact not_or.mpr ⟨not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
        Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,hn⟩
    exact_mod_cast h

theorem small_cofactor_power {p L : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hL : L=5 ∨ L=7) (r : ℕ) : a (L*p^r) ≠ 1 := by
  have hpl : L.Prime := by rcases hL with rfl|rfl <;> decide
  have hL3 : ¬3 ∣ L := by omega
  by_cases hp2 : p=2
  · subst p
    rcases hL with rfl|rfl
    · exact five_dyadic _
    · exact seven_dyadic _
  by_cases he : p=L
  · rw [← he,← pow_succ']
    exact prime_power hp hp3 (by omega)
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨x,hx⟩ := hp.odd_of_ne_two hp2
    omega
  obtain ⟨hc,hn⟩ := small_coprime hp hL hp5 he
  by_cases hr : r < 2
  · interval_cases r
    · simpa using prime_cofactor hpl (by omega) 0
    · rw [pow_one]
      rcases lt_or_gt_of_ne he with h|h
      · rw [mul_comm];exact semiprime hp hpl hp3 (by omega) h
      · exact semiprime hpl hp (by omega) hp3 h
  rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
  · by_cases hu : 3*L < p^s
    · rw [hs,← two_mul]
      intro hh
      apply hn
      apply even_obstruction (k := 0) hp hp3 (by omega : 0 < s) hpl.pos hL3 hc hu
      simpa using hh
    · have hs' : s=1 := by
        by_contra h
        have hh : 5^2 ≤ p^s := by gcongr <;> omega
        omega
      rw [hs,hs']
      rw [hs',pow_one] at hu
      exact (small_checks hp hL hp5 (by omega)).1
  · rw [hs]
    by_cases hu : 3*L < p
    · simpa using odd_large_prime (k := 0) hp (by omega : 0 < s) hpl.pos hL3 hu
    by_cases hs' : s=1
    · rw [hs'];exact (small_checks hp hL hp5 (by omega)).2
    have hl : 3^(0+1)*L ≤ p^2 := by
      have hp25 : 25 ≤ p^2 := by nlinarith
      omega
    have hh := mixed_later (k := 0) (r := 1) (m := 2) hp hp3 hc hpl.pos hL3 hl
      (by decide) (by decide) (seed_small hp hL hp5 he (by omega)) (s-1) (by omega)
    rw [pow_zero,one_mul,show 1+2*(s-1)+2=2*s+1 by omega] at hh
    exact hh
#print axioms small_cofactor_power
