import FilterPrefix

namespace OMA.A070931Work
open OMA.S_oeis_a070931 PowerSeries

lemma certified_block (base len c : ℕ) (hb : 0 < base) (hc : 0 < c)
    (h : ∀ i : Fin len, (c-1)^3 < (base+i.val)^2 ∧ (base+i.val)^2 ≤ c^3 ∧
      (c^3-(base+i.val)^2 = (Nat.sqrt ((base+i.val)^3-1)+1)^2-(base+i.val)^3 ↔
        InitialKnown (base+i.val))) :
    ∀ i : Fin len, P (base+i.val) ↔ InitialKnown (base+i.val) := by
  intro i
  rw [P_iff_certified_cube _ c (by omega) hc (h i).1 (h i).2.1]
  exact (h i).2.2


lemma nth_le_enumerator (n : ℕ) : Nat.nth P n ≤ enumerator n := by
  apply Nat.nth_le_of_strictMonoOn_of_mapsTo enumerator
  · intro m _
    exact enumerator_mem m
  · exact enumerator_strictMono.strictMonoOn _

lemma first_eleven_of_prefix
    (h : ∀ k < 531442, P k ↔ InitialKnown k) :
    ∀ n ≤ 10, a (n+1) = enumerator n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    change Nat.nth P n = enumerator n
    have hu := nth_le_enumerator n
    have hm := Nat.nth_mem_of_infinite P_infinite n
    have hub : Nat.nth P n < 531442 := by
      have he : enumerator n ≤ 531441 := calc
        enumerator n ≤ enumerator 10 := enumerator_strictMono.monotone hn
        _ = 531441 := by norm_num [enumerator]
      omega
    have hk := (h _ hub).mp hm
    unfold InitialKnown at hk
    cases n with
    | zero =>
      norm_num [enumerator] at hu ⊢
      have hp := hm.1
      omega
    | succ m =>
      have hp : Nat.nth P m = enumerator m := by
        simpa only [a, Nat.add_sub_cancel] using ih m (by omega) (by omega)
      have hs := Nat.nth_strictMono P_infinite (Nat.lt_succ_self m)
      rw [hp] at hs
      have hm9 : m ≤ 9 := by omega
      interval_cases m <;> norm_num [enumerator] at hu hs hk ⊢ <;> omega

lemma reduced_sum_square_neg_one (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) : IsSquare (-1 : ZMod (n+m)) := by
  have hnm : (n : ZMod (n+m))+(m : ZMod (n+m))=0 := by
    rw [← Nat.cast_add, ZMod.natCast_self]
  have hez : (p : ZMod (n+m))^2+(n : ZMod (n+m))^2 = 0 := by
    have hh : (p : ZMod (n+m))^2+(n : ZMod (n+m))^2 =
        (g : ZMod (n+m))*((n : ZMod (n+m))^3+(m : ZMod (n+m))^3) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
        congrArg (fun x : ℕ => (x : ZMod (n+m))) he
    linear_combination hh + (g : ZMod (n+m)) *
      ((n : ZMod (n+m))^2-(n : ZMod (n+m))*m+(m : ZMod (n+m))^2) * hnm
  have hunit : IsUnit (n : ZMod (n+m)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (by simpa using hc)
  obtain ⟨u, hu⟩ := hunit
  refine ⟨(p : ZMod (n+m)) * ↑(u⁻¹), ?_⟩
  have hi : (n : ZMod (n+m)) * ↑(u⁻¹) = 1 := by rw [← hu]; simp
  linear_combination -(↑(u⁻¹) : ZMod (n+m))^2 * hez +
    ((n : ZMod (n+m))*↑(u⁻¹)+1)*hi

lemma reduced_sum_two_squares (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) : ∃ x y : ℕ, n+m=x^2+y^2 :=
  Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (reduced_sum_square_neg_one g n m p hc he)

lemma reduced_sum_prime_factors (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) (q : ℕ) (hq : q ∈ (n+m).primeFactors) : q%4 ≠ 3 :=
  Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hq
    (reduced_sum_square_neg_one g n m p hc he)

lemma reduced_cubic_sum_square_neg_one (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) : IsSquare (-1 : ZMod (n^3+m^3)) := by
  have hez : (p : ZMod (n^3+m^3))^2+(n : ZMod (n^3+m^3))^2 = 0 := by
    have hh := congrArg (fun x : ℕ => (x : ZMod (n^3+m^3))) he
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero, Nat.cast_add,
      Nat.cast_pow, Nat.cast_pow] at hh
    exact hh
  have hcop : n.Coprime (n^3+m^3) := by
    rw [Nat.coprime_add_iff_right (dvd_pow_self n (by decide : 3 ≠ 0))]
    exact hc.pow_right 3
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  refine ⟨(p : ZMod (n^3+m^3)) * ↑(u⁻¹), ?_⟩
  have hi : (n : ZMod (n^3+m^3)) * ↑(u⁻¹) = 1 := by rw [← hu]; simp
  linear_combination -(↑(u⁻¹) : ZMod (n^3+m^3))^2 * hez +
    ((n : ZMod (n^3+m^3))*↑(u⁻¹)+1)*hi

lemma reduced_cubic_sum_prime_factors (g n m p : ℕ) (hc : n.Coprime m)
    (he : p^2+n^2=g*(n^3+m^3)) (q : ℕ) (hq : q ∈ (n^3+m^3).primeFactors) : q%4 ≠ 3 :=
  Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hq
    (reduced_cubic_sum_square_neg_one g n m p hc he)

lemma quintic_solution_four_dvd (n p : ℕ) (he : p^2=n^5+n^3+1) : 4 ∣ n := by
  have hn : n%2=0 := by
    have hm := congrArg (fun x : ℕ => x%8) he
    have hn8 : n%8 < 8 := Nat.mod_lt _ (by decide)
    have hp8 : p%8 < 8 := Nat.mod_lt _ (by decide)
    have hn2 : n%8%2=n%2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8)
    interval_cases hnval : n%8 <;> interval_cases hpval : p%8 <;>
      norm_num [Nat.add_mod, Nat.pow_mod, hnval, hpval] at hm <;> omega
  have hred : p^2+n^2=(n^2+1)*(n^3+1^3) := by rw [he]; ring
  obtain ⟨x,y,hxy⟩ := reduced_sum_two_squares (n^2+1) n 1 p (by simp) hred
  have hm := congrArg (fun x : ℕ => x%4) hxy
  have hx : x%4 < 4 := Nat.mod_lt _ (by decide)
  have hy : y%4 < 4 := Nat.mod_lt _ (by decide)
  have hn4 : n%4 < 4 := Nat.mod_lt _ (by decide)
  have hn2 : n%4%2=n%2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)
  apply Nat.dvd_of_mod_eq_zero
  interval_cases hnval : n%4 <;> interval_cases hxval : x%4 <;>
    interval_cases hyval : y%4 <;>
    norm_num [Nat.add_mod, Nat.pow_mod, hnval, hxval, hyval] at hm <;> omega

lemma cube_double_previous (c : ℕ) (hc : 5 ≤ c) : c^3 ≤ 2*(c-1)^3 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hc
  simp only [show 5+u-1=4+u by omega]
  nlinarith [Nat.zero_le (u^3)]

lemma large_square_polynomial (t : ℕ) (ht : 1000 ≤ t) : 864*(t^2+1)^4 < t^9 := by
  have h : 0 < (t : ℤ)^9-864*((t : ℤ)^2+1)^4 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    push_cast
    ring_nf
    positivity
  exact_mod_cast (by linarith : 864*((t : ℤ)^2+1)^4 < (t : ℤ)^9)

set_option maxHeartbeats 1000000 in
lemma not_mem_square_succ_large (t : ℕ) (ht : 1000 ≤ t) : ¬P (t^2+1) := by
  intro hp
  let k := t^2+1
  let c := cubeRoot k
  let s := squareRoot k
  have hk : 0 < k := by dsimp [k]; positivity
  have hc := cubeRoot_spec k hk
  have hs := squareRoot_spec k hk
  change (c-1)^3 < k^2 ∧ k^2 ≤ c^3 at hc
  change (s-1)^2 < k^3 ∧ k^3 ≤ s^2 at hs
  have he := root_equation k hp
  change s^2+k^2=c^3+k^3 at he
  have hc5 : 5 ≤ c := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show c ≤ 4 by omega) 3
    dsimp [k] at hc
    nlinarith [sq_nonneg (t : ℤ)]
  have hcub : c^3 < 2*k^2 := lt_of_le_of_lt (cube_double_previous c hc5) (by omega)
  have hcub2 : c^6 < 4*k^4 := by nlinarith [sq_nonneg (2*(k : ℤ)^2-(c : ℤ)^3)]
  have hbig := large_square_polynomial t ht
  have hsmall : 6*c^2 < t^3 := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show t^3 ≤ 6*c^2 by omega) 3
    dsimp [k] at hcub2
    nlinarith
  have hB : (2*t^3+3*t)^2 < 4*k^3 := by dsimp [k]; nlinarith
  have hsB : 2*t^3+3*t+1 ≤ 2*s := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show 2*s ≤ 2*t^3+3*t by omega) 2
    nlinarith [hs.2]
  have hsB2 := Nat.pow_le_pow_left hsB 2
  have htaux : 3*t^2 ≤ 2*t^3 := by
    have hh := Nat.mul_le_mul_right (t^2) (show 3 ≤ 2*t by omega)
    nlinarith
  have hg : t^3 ≤ 2*(s^2-k^3) := by
    have hh : s^2-k^3+k^3=s^2 := Nat.sub_add_cancel hs.2
    dsimp [k] at hsB2 hh ⊢
    nlinarith
  have hgap : c^3-k^2 < 3*c^2 := by
    have hh : c-1+1=c := by omega
    have hd := Nat.sub_add_cancel hc.2
    have hl := hc.1
    rw [← hh] at hl hd ⊢
    simp only [Nat.add_sub_cancel] at hl hd ⊢
    nlinarith only [hl, hd, Nat.zero_le (c-1)]
  have hsame : s^2-k^3=c^3-k^2 := by omega
  rw [hsame] at hg
  omega



set_option maxHeartbeats 0
set_option maxRecDepth 10000

private lemma square_succ_small_0 : ∀ i : Fin 100, 0 < 0+i.val → ¬testP ((0+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_1 : ∀ i : Fin 100, 0 < 100+i.val → ¬testP ((100+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_2 : ∀ i : Fin 100, 0 < 200+i.val → ¬testP ((200+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_3 : ∀ i : Fin 100, 0 < 300+i.val → ¬testP ((300+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_4 : ∀ i : Fin 100, 0 < 400+i.val → ¬testP ((400+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_5 : ∀ i : Fin 100, 0 < 500+i.val → ¬testP ((500+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_6 : ∀ i : Fin 100, 0 < 600+i.val → ¬testP ((600+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_7 : ∀ i : Fin 100, 0 < 700+i.val → ¬testP ((700+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_8 : ∀ i : Fin 100, 0 < 800+i.val → ¬testP ((800+i.val)^2+1) := by
  decide +kernel

private lemma square_succ_small_9 : ∀ i : Fin 100, 0 < 900+i.val → ¬testP ((900+i.val)^2+1) := by
  decide +kernel

lemma not_mem_square_succ (t : ℕ) (ht : 0 < t) : ¬P (t^2+1) := by
  by_cases hlarge : 1000 ≤ t
  · exact not_mem_square_succ_large t hlarge
  rw [P_iff_testP]
  by_cases h0 : t < 100
  · have h := square_succ_small_0 ⟨t-0, by omega⟩
    have he : 0+(t-0)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h1 : t < 200
  · have h := square_succ_small_1 ⟨t-100, by omega⟩
    have he : 100+(t-100)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h2 : t < 300
  · have h := square_succ_small_2 ⟨t-200, by omega⟩
    have he : 200+(t-200)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h3 : t < 400
  · have h := square_succ_small_3 ⟨t-300, by omega⟩
    have he : 300+(t-300)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h4 : t < 500
  · have h := square_succ_small_4 ⟨t-400, by omega⟩
    have he : 400+(t-400)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h5 : t < 600
  · have h := square_succ_small_5 ⟨t-500, by omega⟩
    have he : 500+(t-500)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h6 : t < 700
  · have h := square_succ_small_6 ⟨t-600, by omega⟩
    have he : 600+(t-600)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h7 : t < 800
  · have h := square_succ_small_7 ⟨t-700, by omega⟩
    have he : 700+(t-700)=t := by omega
    simp only [he] at h
    exact h ht
  by_cases h8 : t < 900
  · have h := square_succ_small_8 ⟨t-800, by omega⟩
    have he : 800+(t-800)=t := by omega
    simp only [he] at h
    exact h ht
  have h := square_succ_small_9 ⟨t-900, by omega⟩
  have he : 900+(t-900)=t := by omega
  simp only [he] at h
  exact h ht


lemma square_pred_gap (t s : ℤ) (ht : 1000 ≤ t) (hs0 : 0 ≤ s)
    (hs : (t^2-1)^3 ≤ s^2) : t^3 ≤ 2*(s^2-(t^2-1)^3) := by
  let B := 2*t^3-3*t
  have ht0 : 0 ≤ t := by omega
  have ht2 : 0 ≤ t-2 := by omega
  have hb0 : 0 ≤ B := by
    have hh : 0 ≤ t*(t-2)*(t+2) := by positivity
    dsimp [B]
    nlinarith only [hh, ht]
  have hb : B^2 < 4*(t^2-1)^3 := by
    dsimp [B]
    nlinarith [sq_nonneg (t-2)]
  have hbs : B < 2*s := by
    by_contra h
    have hp := pow_le_pow_left₀ (show 0 ≤ 2*s by omega) (show 2*s ≤ B by omega) 2
    nlinarith only [hp, hb, hs]
  have hp := pow_le_pow_left₀ (show 0 ≤ B+1 by omega) (show B+1 ≤ 2*s by omega) 2
  have hpoly : 0 ≤ 2*t^3-3*t^2-6*t+5 := by
    have ht3 : 0 ≤ t-3 := by omega
    rw [show 2*t^3-3*t^2-6*t+5=2*(t-3)^3+15*(t-3)^2+30*(t-3)+14 by ring]
    positivity
  dsimp [B] at hp
  nlinarith only [hp, hpoly]

lemma not_mem_square_pred_large (t : ℕ) (ht : 1000 ≤ t) : ¬P (t^2-1) := by
  intro hp
  let k := t^2-1
  let c := cubeRoot k
  let s := squareRoot k
  have ht2 : 1 ≤ t^2 := by nlinarith
  have hkdef : k+1=t^2 := Nat.sub_add_cancel ht2
  have hk : 0 < k := by nlinarith
  have hc := cubeRoot_spec k hk
  have hs := squareRoot_spec k hk
  change (c-1)^3 < k^2 ∧ k^2 ≤ c^3 at hc
  change (s-1)^2 < k^3 ∧ k^3 ≤ s^2 at hs
  have he := root_equation k hp
  change s^2+k^2=c^3+k^3 at he
  have hc5 : 5 ≤ c := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show c ≤ 4 by omega) 3
    nlinarith
  have hcub : c^3 < 2*k^2 := lt_of_le_of_lt (cube_double_previous c hc5) (by omega)
  have hcub2 : c^6 < 4*k^4 := by nlinarith [sq_nonneg (2*(k : ℤ)^2-(c : ℤ)^3)]
  have hkpow : k^4 ≤ t^8 := by
    have hh := Nat.pow_le_pow_left (show k ≤ t^2 by omega) 4
    convert hh using 1; ring
  have hbig : 864*t^8 < t^9 := by
    have hh := Nat.mul_lt_mul_of_pos_right (show 864 < t by omega) (pow_pos (show 0<t by omega) 8)
    nlinarith only [hh]
  have hsmall : 6*c^2 < t^3 := by
    by_contra h
    have hh := Nat.pow_le_pow_left (show t^3 ≤ 6*c^2 by omega) 3
    nlinarith only [hh, hcub2, hkpow, hbig]
  have hgap : c^3-k^2 < 3*c^2 := by
    have hh : c-1+1=c := by omega
    have hd := Nat.sub_add_cancel hc.2
    have hl := hc.1
    rw [← hh] at hl hd ⊢
    simp only [Nat.add_sub_cancel] at hl hd ⊢
    nlinarith only [hl, hd, Nat.zero_le (c-1)]
  have hkZ : (k : ℤ)=(t : ℤ)^2-1 := by
    dsimp [k]
    rw [Nat.cast_sub ht2]
    push_cast
    rfl
  have hsZ : ((t : ℤ)^2-1)^3 ≤ (s : ℤ)^2 := by
    rw [← hkZ]
    exact_mod_cast hs.2
  have hg := square_pred_gap t s (by exact_mod_cast ht) (by positivity) hsZ
  rw [← hkZ] at hg
  have hgapZ : (c : ℤ)^3-(k : ℤ)^2 < 3*(c : ℤ)^2 := by
    have hz : ((c^3-k^2 : ℕ) : ℤ) < (3 : ℤ)*(c : ℤ)^2 := by exact_mod_cast hgap
    rw [Nat.cast_sub hc.2] at hz
    simpa only [Nat.cast_pow] using hz
  have hsmallZ : 6*(c : ℤ)^2 < (t : ℤ)^3 := by exact_mod_cast hsmall
  have heZ : (s : ℤ)^2+(k : ℤ)^2=(c : ℤ)^3+(k : ℤ)^3 := by exact_mod_cast he
  nlinarith only [hg, hgapZ, hsmallZ, heZ]



private lemma square_pred_small_0 : ∀ i : Fin 100, testP ((0+i.val)^2-1) ↔ 0+i.val=11 := by
  decide +kernel

private lemma square_pred_small_1 : ∀ i : Fin 100, testP ((100+i.val)^2-1) ↔ 100+i.val=11 := by
  decide +kernel

private lemma square_pred_small_2 : ∀ i : Fin 100, testP ((200+i.val)^2-1) ↔ 200+i.val=11 := by
  decide +kernel

private lemma square_pred_small_3 : ∀ i : Fin 100, testP ((300+i.val)^2-1) ↔ 300+i.val=11 := by
  decide +kernel

private lemma square_pred_small_4 : ∀ i : Fin 100, testP ((400+i.val)^2-1) ↔ 400+i.val=11 := by
  decide +kernel

private lemma square_pred_small_5 : ∀ i : Fin 100, testP ((500+i.val)^2-1) ↔ 500+i.val=11 := by
  decide +kernel

private lemma square_pred_small_6 : ∀ i : Fin 100, testP ((600+i.val)^2-1) ↔ 600+i.val=11 := by
  decide +kernel

private lemma square_pred_small_7 : ∀ i : Fin 100, testP ((700+i.val)^2-1) ↔ 700+i.val=11 := by
  decide +kernel

private lemma square_pred_small_8 : ∀ i : Fin 100, testP ((800+i.val)^2-1) ↔ 800+i.val=11 := by
  decide +kernel

private lemma square_pred_small_9 : ∀ i : Fin 100, testP ((900+i.val)^2-1) ↔ 900+i.val=11 := by
  decide +kernel

lemma mem_square_pred_iff (t : ℕ) : P (t^2-1) ↔ t=11 := by
  by_cases hlarge : 1000 ≤ t
  · have hn := not_mem_square_pred_large t hlarge
    simp only [hn, false_iff]
    omega
  rw [P_iff_testP]
  by_cases h0 : t < 100
  · have h := square_pred_small_0 ⟨t-0, by omega⟩
    have he : 0+(t-0)=t := by omega
    simpa only [he] using h
  by_cases h1 : t < 200
  · have h := square_pred_small_1 ⟨t-100, by omega⟩
    have he : 100+(t-100)=t := by omega
    simpa only [he] using h
  by_cases h2 : t < 300
  · have h := square_pred_small_2 ⟨t-200, by omega⟩
    have he : 200+(t-200)=t := by omega
    simpa only [he] using h
  by_cases h3 : t < 400
  · have h := square_pred_small_3 ⟨t-300, by omega⟩
    have he : 300+(t-300)=t := by omega
    simpa only [he] using h
  by_cases h4 : t < 500
  · have h := square_pred_small_4 ⟨t-400, by omega⟩
    have he : 400+(t-400)=t := by omega
    simpa only [he] using h
  by_cases h5 : t < 600
  · have h := square_pred_small_5 ⟨t-500, by omega⟩
    have he : 500+(t-500)=t := by omega
    simpa only [he] using h
  by_cases h6 : t < 700
  · have h := square_pred_small_6 ⟨t-600, by omega⟩
    have he : 600+(t-600)=t := by omega
    simpa only [he] using h
  by_cases h7 : t < 800
  · have h := square_pred_small_7 ⟨t-700, by omega⟩
    have he : 700+(t-700)=t := by omega
    simpa only [he] using h
  by_cases h8 : t < 900
  · have h := square_pred_small_8 ⟨t-800, by omega⟩
    have he : 800+(t-800)=t := by omega
    simpa only [he] using h
  have h := square_pred_small_9 ⟨t-900, by omega⟩
  have he : 900+(t-900)=t := by omega
  simpa only [he] using h


lemma first_eleven (n : ℕ) (hn : n ≤ 10) : a (n+1)=enumerator n :=
  first_eleven_of_prefix initial_segment_531442 n hn

lemma first_six : ∀ n ≤ 5, a (n+1)=enumerator n := by
  intro n hn
  exact first_eleven n (by omega)

lemma initial_segment_10000 (k : ℕ) (hk : k < 10000) :
    P k ↔ k=1 ∨ k=64 ∨ k=68 ∨ k=120 ∨ k=729 ∨ k=4096 := by
  rw [initial_segment_531442 k (by omega)]
  unfold InitialKnown
  omega

lemma recurrence_implies_expected
    (hinit : ∀ n ≤ 10, a (n+1)=enumerator n)
    (hr : ∀ n > 11, (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+
      21*a (n-5)-7*a (n-6)+a (n-7)) : ∀ n > 0, a n=expected n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 11
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [show m.succ=m+1 from rfl, expected_succ_eq_enumerator]
      exact hinit m (by omega)
    · have hrec := hr n (by omega)
      have hexp := expected_recurrence n (by omega)
      rw [ih (n-1) (by omega) (by omega), ih (n-2) (by omega) (by omega),
        ih (n-3) (by omega) (by omega), ih (n-4) (by omega) (by omega),
        ih (n-5) (by omega) (by omega), ih (n-6) (by omega) (by omega),
        ih (n-7) (by omega) (by omega)] at hrec
      exact_mod_cast hrec.trans hexp.symm

lemma recurrence_implies_claim
    (hinit : ∀ n ≤ 10, a (n+1)=enumerator n)
    (hr : ∀ n > 11, (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+
      21*a (n-5)-7*a (n-6)+a (n-7)) : Claim := by
  refine ⟨?_, hr⟩
  have hs : (mk fun n => if n=0 then (0 : ℚ) else (a n : ℚ)) =
      (mk fun n => (expected n : ℚ)) := by
    ext n
    by_cases hn : n=0
    · subst n; simp [expected]
    · simp only [coeff_mk, if_neg hn, recurrence_implies_expected hinit hr n (by omega)]
  rw [hs]
  exact expected_generating_function

lemma recurrence_iff_classification :
    (∀ n > 11, (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+
      21*a (n-5)-7*a (n-6)+a (n-7)) ↔
      (∀ k, P k → k=68 ∨ k=120 ∨ ∃ t : ℕ, k=t^6) := by
  constructor
  · intro hr
    exact claim_implies_classification
      (recurrence_implies_claim (first_eleven_of_prefix initial_segment_531442) hr)
  · intro hc
    exact (classification_implies_claim hc).2


lemma cubeRoot_dvd_reduction (k : ℕ) (hk : P k) (hd : cubeRoot k ∣ k) :
    (∃ t : ℕ, k=t^6) ∨ ∃ n p : ℕ, 2 ≤ n ∧ k=n*(n^2+1) ∧ p^2=n^5+n^3+1 := by
  obtain ⟨g,n,m,p,hg,hkgn,hcgm,hsgp,hcop,he,hl,hu⟩ := reduced_parameters k hk
  rw [hcgm, hkgn] at hd
  have hmn : m ∣ n := Nat.dvd_of_mul_dvd_mul_left hg hd
  have hm : m=1 := Nat.eq_one_of_dvd_coprimes hcop hmn (dvd_refl m)
  subst m
  norm_num at he hl hu
  have huNat : g<n^2+3 := by
    exact_mod_cast (show (g : ℤ)<(n : ℤ)^2+3 by linarith)
  have hcases : g=n^2 ∨ g=n^2+1 ∨ g=n^2+2 := by omega
  rcases hcases with h0 | h1 | h2
  · left
    apply (square_or_cube_mem_iff k hk.1 (Or.inr ⟨n, ?_⟩)).mp hk
    rw [hkgn, h0]
    ring
  · right
    have hp : p^2=n^5+n^3+1 := by rw [h1] at he; nlinarith only [he]
    have hn0 : 0 < n := by
      by_contra h
      have hn : n=0 := by omega
      simp [hn] at hkgn
      have := hk.1
      omega
    have hn4 := quintic_solution_four_dvd n p hp
    obtain ⟨r,hr⟩ := hn4
    refine ⟨n,p,by omega,?_,hp⟩
    rw [hkgn, h1]
    ring
  · exfalso
    apply quintic_two_not_square n p
    rw [h2] at he
    nlinarith only [he]


end OMA.A070931Work
#print axioms OMA.A070931Work.minCube_eq_of_certificate
#print axioms OMA.A070931Work.minSquare_eq_of_certificate
#print axioms OMA.A070931Work.sixth_power_mem
#print axioms OMA.A070931Work.mem_68
#print axioms OMA.A070931Work.mem_120
#print axioms OMA.A070931Work.cubeRoot_spec
#print axioms OMA.A070931Work.squareRoot_spec
#print axioms OMA.A070931Work.minCube_formula
#print axioms OMA.A070931Work.minSquare_formula
#print axioms OMA.A070931Work.P_iff_testP
#print axioms OMA.A070931Work.initial_segment
#print axioms OMA.A070931Work.minCube_cube_zero
#print axioms OMA.A070931Work.minSquare_square_zero
#print axioms OMA.A070931Work.zero_gaps_iff
#print axioms OMA.A070931Work.square_or_cube_mem_iff
#print axioms OMA.A070931Work.enumerator_strictMono
#print axioms OMA.A070931Work.enumerator_mem
#print axioms OMA.A070931Work.P_infinite
#print axioms OMA.A070931Work.enumerator_surjective_of_classification
#print axioms OMA.A070931Work.a_eq_enumerator_of_classification
#print axioms OMA.A070931Work.expected_eq
#print axioms OMA.A070931Work.expected_recurrence
#print axioms OMA.A070931Work.expected_generating_function
#print axioms OMA.A070931Work.expected_succ_eq_enumerator
#print axioms OMA.A070931Work.a_eq_expected_of_classification
#print axioms OMA.A070931Work.classification_implies_claim
#print axioms OMA.A070931Work.claim_implies_a_eq_expected
#print axioms OMA.A070931Work.claim_implies_classification
#print axioms OMA.A070931Work.claim_iff_classification
#print axioms OMA.A070931Work.root_equation
#print axioms OMA.A070931Work.common_divisor_squareRoot
#print axioms OMA.A070931Work.reduced_parameters
#print axioms OMA.A070931Work.quintic_solution_mem
#print axioms OMA.A070931Work.quintic_two_not_square
#print axioms OMA.A070931Work.claim_implies_quintic_classification
#print axioms OMA.A070931Work.near_polynomial_positive
#print axioms OMA.A070931Work.near_cube_bound
#print axioms OMA.A070931Work.near_separation
#print axioms OMA.A070931Work.not_mem_near_sixth_power
#print axioms OMA.A070931Work.before_polynomial_positive
#print axioms OMA.A070931Work.before_separation
#print axioms OMA.A070931Work.not_mem_before_sixth_power
#print axioms OMA.A070931Work.quartic_not_cube
#print axioms OMA.A070931Work.quartic_family_not_mem
#print axioms OMA.A070931Work.nthRoot_two_eq_sqrt
#print axioms OMA.A070931Work.P_iff_certified_cube
#print axioms OMA.A070931Work.certified_block
#print axioms OMA.A070931Work.initial_segment_531442
#print axioms OMA.A070931Work.nth_le_enumerator
#print axioms OMA.A070931Work.first_eleven_of_prefix
#print axioms OMA.A070931Work.reduced_sum_square_neg_one
#print axioms OMA.A070931Work.reduced_sum_two_squares
#print axioms OMA.A070931Work.reduced_sum_prime_factors
#print axioms OMA.A070931Work.reduced_cubic_sum_square_neg_one
#print axioms OMA.A070931Work.reduced_cubic_sum_prime_factors
#print axioms OMA.A070931Work.quintic_solution_four_dvd
#print axioms OMA.A070931Work.cube_double_previous
#print axioms OMA.A070931Work.large_square_polynomial
#print axioms OMA.A070931Work.not_mem_square_succ_large
#print axioms OMA.A070931Work.not_mem_square_succ
#print axioms OMA.A070931Work.square_pred_gap
#print axioms OMA.A070931Work.not_mem_square_pred_large
#print axioms OMA.A070931Work.mem_square_pred_iff
#print axioms OMA.A070931Work.first_eleven
#print axioms OMA.A070931Work.first_six
#print axioms OMA.A070931Work.initial_segment_10000
#print axioms OMA.A070931Work.recurrence_implies_expected
#print axioms OMA.A070931Work.recurrence_implies_claim
#print axioms OMA.A070931Work.recurrence_iff_classification
#print axioms OMA.A070931Work.cubeRoot_dvd_reduction
