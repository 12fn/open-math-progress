namespace A280443

section Sequences
variable (E c : ℕ → ℚ)
variable (hE0 : E 0 = 1)
variable (hE : ∀ n : ℕ, 1 ≤ n →
  ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0)
variable (hc0 : c 0 = 1)
variable (hc : ∀ n : ℕ, 1 ≤ n →
  (n : ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
    (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k))

include hE0 hE hc0 hc
lemma c_one : c 1 = 1/2 := by
  have he := hE 1 (by omega)
  norm_num [Finset.sum_range_succ, hE0] at he
  have h := hc 1 (by omega)
  norm_num [hc0] at h
  linarith

lemma c_two : c 2 = 11/8 := by
  have he1 := hE 1 (by omega)
  norm_num [Finset.sum_range_succ, hE0] at he1
  have he2 := hE 2 (by omega)
  norm_num [Finset.sum_range_succ, hE0, Nat.choose] at he2
  have h1 := c_one E c hE0 hE hc0 hc
  have h2 := c_recurrence E c hc 1
  norm_num [Finset.sum_range_succ, hc0, h1] at h2
  nlinarith

lemma prime_dvd_numerator_periodic (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (p:ℤ) ∣ (c (n+k*((p-1)/2))).num ↔ (p:ℤ) ∣ (c n).num := by
  let : Fact p.Prime := ⟨hp⟩
  let t := (p-1)/2
  let Q : Polynomial (ZMod p) :=
    ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
      (1 + Polynomial.C (((2*j+1:ℕ):ZMod p)^2) * Polynomial.X)^2
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨j,hj⟩ := ho; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hd : Q.natDegree ≤ t := Q_degree p t
  have h0 := mod_characterization E c hE0 hE hc0 hc p n hp ho hn
  have hk := mod_characterization E c hE0 hE hc0 hc p (n+k*t) hp ho (by omega)
  change ((p:ℤ) ∣ (c n).num ↔ geomCoeff t ((-1:ZMod p)^t) Q n = 0) at h0
  change ((p:ℤ) ∣ (c (n+k*t)).num ↔ geomCoeff t ((-1:ZMod p)^t) Q (n+k*t) = 0) at hk
  rw [hk, h0, geomCoeff_add_mul t ht _ Q hd n hn k]
  have hnonzero : (((-1:ZMod p)^t)^k) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  simp only [mul_eq_zero, hnonzero, false_or]

lemma prime_avoids_one_progression (p : ℕ) (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    ¬ (p : ℤ) ∣ (c (1 + k*((p-1)/2))).num := by
  let : Fact p.Prime := ⟨hp⟩
  let t := (p-1)/2
  let Q : Polynomial (ZMod p) :=
    ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
      (1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X) ^ 2
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨j,hj⟩ := ho; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hd : Q.natDegree ≤ t := Q_degree p t
  have h1 := mod_characterization E c hE0 hE hc0 hc p 1 hp ho (by omega)
  have hn := mod_characterization E c hE0 hE hc0 hc p (1+k*t) hp ho (by omega)
  change ((p : ℤ) ∣ (c 1).num ↔ geomCoeff t ((-1 : ZMod p)^t) Q 1 = 0) at h1
  change ((p : ℤ) ∣ (c (1+k*t)).num ↔ geomCoeff t ((-1 : ZMod p)^t) Q (1+k*t) = 0) at hn
  have hnot : ¬ (p : ℤ) ∣ (c 1).num := by
    rw [c_one E c hE0 hE hc0 hc]
    norm_num
    exact_mod_cast hp.not_dvd_one
  rw [hn, geomCoeff_one_add_mul t ht _ Q hd k]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    (mt h1.mpr hnot)

lemma avoids_finite_odd_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ (c n).num := by
  let L := ∏ p ∈ P, (p-1)/2
  have hL : 0 < L := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨hprime, hodd⟩ := hP p hp
    have hp2 := hprime.two_le
    obtain ⟨j,hj⟩ := hodd
    omega
  refine ⟨1+B*L, ?_, ?_⟩
  · nlinarith
  · intro p hp
    obtain ⟨hprime, hodd⟩ := hP p hp
    have hdiv : (p-1)/2 ∣ L := Finset.dvd_prod_of_mem (fun p => (p-1)/2) hp
    obtain ⟨k,hk⟩ := hdiv
    have heq : 1+B*L = 1+(B*k)*((p-1)/2) := by rw [hk]; ring
    rw [heq]
    exact prime_avoids_one_progression E c hE0 hE hc0 hc p hprime hodd (B*k)

lemma avoids_finite_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ (c n).num := by
  obtain ⟨n,hn,havoid⟩ := avoids_finite_odd_primes E c hE0 hE hc0 hc
    (P.filter Odd) (by
      intro p hp
      exact ⟨hP p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩) B
  refine ⟨n,hn,?_⟩
  intro p hp
  rcases (hP p hp).eq_two_or_odd with rfl | ho
  · intro hd
    have h0 := Int.emod_eq_zero_of_dvd hd
    have h1 := Int.odd_iff.mp (numerator_odd E c hE0 hE hc0 hc n)
    norm_num at h0
    omega
  · exact havoid p (Finset.mem_filter.mpr ⟨hp, Nat.odd_iff.mpr ho⟩)

lemma ratio_ne_one_iff_odd_prime (n : ℕ) :
    ratio (c n) (2*n).factorial ≠ 1 ↔
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ 2*n ∧ (p:ℤ) ∣ (c n).num := by
  rw [ratio_factorial_ne_one_iff _ _ (numerator_ne_zero E c hE0 hE hc0 hc n)]
  constructor
  · rintro ⟨p,hp,hle,hd⟩
    refine ⟨p,hp,?_,hle,hd⟩
    rcases hp.eq_two_or_odd with rfl | ho
    · have h0 := Int.emod_eq_zero_of_dvd hd
      have h1 := Int.odd_iff.mp (numerator_odd E c hE0 hE hc0 hc n)
      norm_num at h0
      omega
    · exact Nat.odd_iff.mpr ho
  · rintro ⟨p,hp,ho,hle,hd⟩
    exact ⟨p,hp,hle,hd⟩

lemma ratio_eq_gcd_coeff (n : ℕ) :
    ratio (c n) (2*n).factorial = (Nat.gcd (c n).num.natAbs (2*n).factorial : ℤ) :=
  ratio_eq_gcd _ _ (Nat.factorial_pos _) (numerator_ne_zero E c hE0 hE hc0 hc n)

lemma tail_iff_polynomial_cover :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ratio (c n) (2*n).factorial ≠ 1) ↔
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ,
      p.Prime ∧ Odd p ∧ p ≤ 2*n ∧
      let t := (p-1)/2
      let Q : Polynomial (ZMod p) :=
        ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
          (1 + Polynomial.C (((2*j+1:ℕ):ZMod p)^2) * Polynomial.X)^2
      geomCoeff t ((-1:ZMod p)^t) Q n = 0) := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨p,hp,ho,hle,hd⟩ :=
      (ratio_ne_one_iff_odd_prime E c hE0 hE hc0 hc n).mp (hN n hn)
    refine ⟨p,hp,ho,hle,?_⟩
    have hn1 : 1 ≤ n := by have := hp.two_le; omega
    exact (mod_characterization E c hE0 hE hc0 hc p n hp ho hn1).mp hd
  · rintro ⟨N,hN⟩
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨p,hp,ho,hle,hzero⟩ := hN n hn
    apply (ratio_ne_one_iff_odd_prime E c hE0 hE hc0 hc n).mpr
    refine ⟨p,hp,ho,hle,?_⟩
    have hn1 : 1 ≤ n := by have := hp.two_le; omega
    exact (mod_characterization E c hE0 hE hc0 hc p n hp ho hn1).mpr hzero

lemma progression_ne_one (k : ℕ) : ratio (c (7+5*k)) (2*(7+5*k)).factorial ≠ 1 := by
  apply (ratio_ne_one_iff_odd_prime E c hE0 hE hc0 hc (7+5*k)).mpr
  refine ⟨11,by norm_num,by decide,by omega,?_⟩
  have hperiod := prime_dvd_numerator_periodic E c hE0 hE hc0 hc
    11 (by norm_num) (by decide) 2 (by omega) (k+1)
  have hnum : (11:ℤ) ∣ (c 2).num := by rw [c_two E c hE0 hE hc0 hc]; norm_num
  have hd := hperiod.mpr hnum
  have heq : 2+(k+1)*((11-1)/2) = 7+5*k := by omega
  simpa only [heq] using hd

lemma arbitrarily_large_nonones (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ ratio (c n) (2*n).factorial ≠ 1 := by
  exact ⟨7+5*B, by omega, progression_ne_one E c hE0 hE hc0 hc B⟩

end Sequences
end A280443
