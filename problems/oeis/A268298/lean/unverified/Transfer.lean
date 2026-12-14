import NextDigit
open Finset OMA.S_oeis_a268298
namespace A268298

def interior (p r t L : ℕ) : ℤ :=
  ∑ z ∈ L.divisorsAntidiagonal, inner p r (t*z.2) z.1

lemma interior_lift {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (L r : ℕ) :
    interior p (r+2) t L ≡ interior p r t L * p [ZMOD (p:ℤ)^(r+3)] := by
  rw [interior, interior, sum_mul]
  apply Int.ModEq.sum
  intro z hz
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  exact inner_lift hp (Nat.mul_pos ht hg) hf r

lemma interior_persist {p t m r : ℕ} (hp : p.Prime) (ht : 0 < t) (L : ℕ)
    (hm : m ≤ r+2) (hn : ¬ (p:ℤ)^m ∣ interior p r t L) (i : ℕ) :
    ¬ (p:ℤ)^(m+i) ∣ interior p (r+2*i) t L := by
  induction i with
  | zero => simpa using hn
  | succ i ih =>
    intro h
    rw [show r+2*(i+1) = r+2*i+2 by omega] at h
    have hh := Int.ModEq.trans
      ((interior_lift hp ht L (r+2*i)).symm.of_dvd
        (pow_dvd_pow _ (by omega : m+(i+1) ≤ r+2*i+3)))
      (Int.modEq_zero_iff_dvd.mpr h)
    rw [Int.modEq_zero_iff_dvd, ← add_assoc, pow_succ,
      mul_dvd_mul_iff_right (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)] at hh
    exact ih hh

lemma ends_vanish {p u v r b m : ℕ} (hp : p.Prime) (hu : 0 < u) (hv : 0 < v)
    (hb : 2 < p^b) (hv' : v ≤ p^b) (hm : b+m ≤ r) (hm' : 0 < m) :
    G (u*p^r) v ≡ 0 [ZMOD (p:ℤ)^(m+1)] := by
  have hh := Nat.pow_le_pow_right hp.pos (by omega : b+1 ≤ r)
  rw [pow_succ] at hh
  have h1 := Nat.le_mul_of_pos_left (p^r) hu
  have h2 := hp.two_le
  by_cases h : v=1
  · rw [h,G_unit (by nlinarith)]
  exact Int.modEq_zero_iff_dvd.mpr (G_tail hp (dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _)
    (by omega) hv' (by nlinarith))

lemma split_inner (p r u v : ℕ) :
    (∑ j ∈ range (r+2+1), G (u*p^(r+2-j)) (v*p^j)) =
      inner p r u v + G (u*p^(r+2)) v + G u (v*p^(r+2)) := by
  rw [sum_range_succ,sum_range_succ',inner]
  simp only [Nat.sub_zero,Nat.sub_self,pow_zero,mul_one]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [show r+2-(j+1)=r-j+1 by omega]

lemma reduce_interior {p k L r b m : ℕ} (hp : p.Prime) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L*p^(r+2))
    (ht : 3^(k+1)*L ≤ p^b) (hm : b+m ≤ r+2) (hm' : 0 < m) :
    a (3^k*(L*p^(r+2))) - 1 ≡ interior p r (3^(k+1)) L [ZMOD (p:ℤ)^(m+1)] := by
  let t := 3^(k+1)
  have ht0 : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  change t*L ≤ p^b at ht
  have hb : 2 < p^b := by nlinarith
  have hp0 := hp.pos
  rw [residual (by positivity) h3,sum_prime_factor hp hc _ (fun f g => G (t*g) f),interior]
  apply Int.ModEq.sum
  intro z hz
  have hf := Nat.fst_mem_divisors_of_mem_antidiagonal hz
  have hg := Nat.snd_mem_divisors_of_mem_antidiagonal hz
  have hf0 := Nat.pos_of_mem_divisors hf
  have hg0 := Nat.pos_of_mem_divisors hg
  have hfL := Nat.le_of_dvd hL (Nat.mem_divisors.mp hf).1
  have hgL := Nat.le_of_dvd hL (Nat.mem_divisors.mp hg).1
  have hu0 := Nat.mul_pos (by omega : 0 < t) hg0
  have h1 := ends_vanish hp hu0 hf0 hb (by nlinarith) hm hm'
  have h2 := (ends_vanish hp hf0 hu0 hb ((Nat.mul_le_mul_left _ hgL).trans ht) hm hm').neg
  rw [← G_swap,neg_zero] at h2
  simp_rw [← mul_assoc t]
  rw [split_inner]
  simpa only [add_zero] using ((Int.ModEq.refl (inner p r (t*z.2) z.1)).add h1).add h2

theorem mixed_transfer {p k L r b m : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L)
    (ht : 3^(k+1)*L ≤ p^b) (hm : b+m ≤ r+2) (hm' : 0 < m)
    (hn : ¬ (p:ℤ)^(m+1) ∣ interior p r (3^(k+1)) L) (i : ℕ) :
    a (3^k*(L*p^(r+2*i+2))) ≠ 1 := by
  have hb : 0 < b := by
    by_contra! h
    rw [show b=0 by omega,pow_zero] at ht
    have h1 := one_lt_pow₀ (by decide : 1 < 3) (by omega : k+1 ≠ 0)
    nlinarith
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

lemma two_anti (H : ℕ → ℕ → ℤ) :
    (∑ z ∈ Nat.divisorsAntidiagonal 2, H z.1 z.2) = H 1 2 + H 2 1 := by
  rw [Nat.sum_divisorsAntidiagonal H, Nat.Prime.divisors Nat.prime_two]
  simp

lemma interior_two (p r : ℕ) :
    interior p r 3 2 = inner p r 6 1 + inner p r 3 2 := by
  rw [interior,two_anti (fun f g => inner p r (3*g) f)]

lemma central_two : central 3 2 = 0 := by
  rw [central,two_anti (fun f g => D (3*g) f - D f (3*g))]
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma five_seed : (¬ (5:ℤ)^4 ∣ interior 5 3 3 2) ∧ (¬ (5:ℤ)^5 ∣ interior 5 4 3 2) := by
  simp only [interior_two,inner,sum_range_succ,sum_range_zero,G,B,F,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma double_power_formula {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (r : ℕ) : a (2*p^(r+2))-1 = interior p r 3 2 + G (6*p^(r+2)) 1 + G 6 (p^(r+2))
      + G (3*p^(r+2)) 2 + G 3 (2*p^(r+2)) := by
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) hp3.symm
  have h3 : ¬3 ∣ 2*p^(r+2) :=
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim (by decide)
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))
  have hc : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)
  have hp0 := hp.pos
  have h := residual (k := 0) (by positivity : 0 < 2*p^(r+2)) h3
  rw [pow_zero,one_mul,pow_one,sum_prime_factor hp hc _ (fun f g => G (3*g) f)] at h
  simp_rw [← mul_assoc 3,split_inner] at h
  rw [two_anti (fun f g => inner p r (3*g) f + G (3*g*p^(r+2)) f + G (3*g) (f*p^(r+2)))] at h
  rw [h,interior_two,one_mul,mul_one]
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma five_small : a (2*5^3) ≠ 1 ∧ a (2*5^4) ≠ 1 := by
  constructor
  · intro h
    have he := double_power_formula (by decide : Nat.Prime 5) (by decide) (by decide) 1
    rw [h,sub_self] at he
    apply (show (0:ℤ) ≠ _ from ?_) he
    simp only [interior_two,inner,sum_range_succ,sum_range_zero,G,B,F,
      Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · intro h
    have he := double_power_formula (by decide : Nat.Prime 5) (by decide) (by decide) 2
    rw [h,sub_self] at he
    apply (show (0:ℤ) ≠ _ from ?_) he
    simp only [interior_two,inner,sum_range_succ,sum_range_zero,G,B,F,
      Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

lemma five_many (r : ℕ) (hr : 3 ≤ r) : a (2*5^r) ≠ 1 := by
  have hp : Nat.Prime 5 := by decide
  by_cases h : r < 5
  · interval_cases r
    · exact five_small.1
    · exact five_small.2
  rcases Nat.even_or_odd r with ⟨i,hi⟩|⟨i,hi⟩
  · have hh := mixed_transfer (k := 0) (L := 2) (r := 4) (b := 2) (m := 4)
      hp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      five_seed.2 (i-3)
    rw [pow_zero,one_mul,show 4+2*(i-3)+2=r by omega] at hh
    exact hh
  · have hh := mixed_transfer (k := 0) (L := 2) (r := 3) (b := 2) (m := 3)
      hp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      five_seed.1 (i-2)
    rw [pow_zero,one_mul,show 3+2*(i-2)+2=r by omega] at hh
    exact hh

theorem twice_many {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 3 ≤ r) :
    a (2*p^r) ≠ 1 := by
  by_cases h : p = 5
  · subst p;exact five_many r hr
  have h7 : 7 ≤ p := by
    obtain ⟨v,hv⟩ := hp.odd_of_ne_two (by omega)
    omega
  simpa using large_prime_power (k := 0) (L := 2) hp hr (by decide) (by decide)
    (by norm_num;omega) (by simp [central_two];omega)
#print axioms twice_many
