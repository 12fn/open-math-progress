import OMAStatements.S_oeis_a245204

namespace A245204
open OMA.S_oeis_a245204 Finset

theorem tab_length (n : ℕ) : (eulerTab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [eulerTab, ih]

theorem tab_agrees {k n : ℕ} (h : k < n) : (eulerTab n).getD k 0 = eulerQuarter k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hk | rfl
    · simpa [eulerTab, List.getD_eq_getElem?_getD, List.getElem?_append,
        tab_length, hk] using ih hk
    · rfl

theorem quarter_rec (n : ℕ) :
    eulerQuarter n = (1 / 4 : ℚ)^n -
      (1 / 2) * ∑ k ∈ range n, (n.choose k : ℚ) * eulerQuarter k := by
  conv_lhs => unfold eulerQuarter
  simp only [eulerTab, List.getD_eq_getElem?_getD, List.getElem?_append, tab_length,
    lt_irrefl, ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  congr 2
  apply sum_congr rfl
  intro k hk
  rw [← List.getD_eq_getElem?_getD, tab_agrees (mem_range.mp hk)]

end A245204

namespace A245204
open OMA.S_oeis_a245204 Finset

def coeff (n k : ℕ) : ℤ := n.choose k * 2 * 4^(n-(k+1))

def U (n : ℕ) : ℤ :=
  1 - ∑ k : Fin n, coeff n k * U k
termination_by n
decreasing_by exact k.isLt

theorem U_rec (n : ℕ) : U n = 1 - ∑ k ∈ range n, coeff n k * U k := by
  rw [U, Fin.sum_univ_eq_sum_range (fun k => coeff n k * U k)]

theorem twice_coeff {n k : ℕ} (hk : k < n) :
    2 * coeff n k = (n.choose k : ℤ) * 4^(n-k) := by
  have he : n-k = n-(k+1)+1 := by omega
  rw [he, pow_succ, coeff]
  ring

theorem scale_quarter (n : ℕ) : (4 : ℚ)^n * eulerQuarter n = U n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [quarter_rec, U_rec, mul_sub, ← mul_pow]
    norm_num only [show (4:ℚ)*(1/4)=1 by norm_num, one_pow, Int.cast_sub, Int.cast_one,
      Int.cast_sum, Int.cast_mul]
    congr 1
    rw [← mul_assoc, mul_sum]
    apply sum_congr rfl
    intro k hk
    have hl := mem_range.mp hk
    rw [← ih k hl, coeff]
    push_cast
    have he : (4:ℚ)^n = 4^(n-(k+1)) * 4 * 4^k := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rw [he]
    ring

end A245204

namespace A245204
open OMA.S_oeis_a245204 Finset

theorem U_odd (n : ℕ) : Odd (U n) := by
  rw [U_rec, Int.odd_iff]
  have h : (2:ℤ) ∣ ∑ k ∈ range n, coeff n k * U k := by
    apply dvd_sum
    intro k _
    exact ⟨(n.choose k : ℤ)*4^(n-(k+1))*U k, by unfold coeff; ring⟩
  omega

theorem quarter_num (n : ℕ) : (eulerQuarter n).num = U n := by
  have he : eulerQuarter n = (U n : ℚ) / ((4:ℤ)^n : ℤ) := by
    rw [eq_div_iff (by positivity)]
    push_cast
    rw [mul_comm, scale_quarter]
  rw [he]
  apply Rat.num_div_eq_of_coprime (by positivity)
  rw [Int.natAbs_pow]
  exact ((Nat.coprime_two_right.mpr (U_odd n).natAbs).pow_right 2).pow_right n

def M (n q : ℕ) : ℤ := ∑ j ∈ range q, (-1 : ℤ)^j * (4*j+1 : ℤ)^n

theorem alt_telescope (f : ℕ → ℤ) (q : ℕ) :
    ∑ j ∈ range q, (-1:ℤ)^j * (f j + f (j+1)) = f 0 - (-1:ℤ)^q*f q := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, ih, pow_succ]; ring

theorem shifted_moment (n q : ℕ) :
    ∑ k ∈ range (n+1), (n.choose k : ℤ)*4^(n-k)*M k q =
      ∑ j ∈ range q, (-1:ℤ)^j * (4*j+1+4 : ℤ)^n := by
  simp only [M, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [add_pow, mul_sum]
  apply sum_congr rfl
  intro k hk
  ring

theorem moment_boundary (n q : ℕ) :
    2 * M n q + ∑ k ∈ range n, 2 * coeff n k * M k q =
      1 - (-1 : ℤ)^q * (4*q+1 : ℤ)^n := by
  have hb := alt_telescope (fun j => (4*j+1 : ℤ)^n) q
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_add,
    one_pow, mul_add, mul_one, sum_add_distrib] at hb
  have hs := shifted_moment n q
  rw [sum_range_succ] at hs
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hs
  have hh : ∑ k ∈ range n, 2 * coeff n k * M k q =
      ∑ k ∈ range n, (n.choose k : ℤ)*4^(n-k)*M k q := by
    apply sum_congr rfl
    intro k hk
    rw [twice_coeff (mem_range.mp hk)]
  rw [hh]
  change M n q + _ = _ at hb
  have hr : ∑ j ∈ range q, (-1:ℤ)^j*(4*(j:ℤ)+4+1)^n =
      ∑ j ∈ range q, (-1:ℤ)^j*(4*j+1+4 : ℤ)^n := by
    apply sum_congr rfl
    intro j _
    ring
  rw [hr, ← hs] at hb
  linarith

end A245204

namespace A245204
open OMA.S_oeis_a245204 Finset

theorem U_mod_odd (n q : ℕ) (hq : Odd q) : (U n : ZMod q) = (M n q : ZMod q) := by
  have hu : IsUnit (2 : ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_right.mpr hq).symm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hb := congrArg (fun a : ℤ => (a : ZMod q)) (moment_boundary n q)
    rw [hq.neg_one_pow] at hb
    push_cast at hb
    simp only [ZMod.natCast_self, mul_zero, zero_add, one_pow, neg_mul, one_mul, sub_neg_eq_add] at hb
    rw [U_rec]
    push_cast
    have hs : (∑ k ∈ range n, 2 * (coeff n k : ZMod q) * (M k q : ZMod q)) =
        2 * ∑ k ∈ range n, (coeff n k : ZMod q) * (U k : ZMod q) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [ih k (mem_range.mp hk), mul_assoc]
    rw [hs] at hb
    apply hu.mul_left_cancel
    linear_combination -hb

theorem num_mod_moment (n q : ℕ) (hq : Odd q) :
    ((eulerQuarter n).num : ZMod q) =
      ∑ j ∈ range q, (-1 : ZMod q)^j * (4*j+1 : ZMod q)^n := by
  rw [quarter_num, U_mod_odd n q hq]
  simp [M]

end A245204

namespace A245204
open OMA.S_oeis_a245204 Finset

theorem num_period {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≡ b [MOD p-1]) :
    ((eulerQuarter a).num : ZMod p) = ((eulerQuarter b).num : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [num_mod_moment _ _ (hp.odd_of_ne_two hp2)]
  apply sum_congr rfl
  intro j _
  congr 1
  by_cases hz : (4*j+1 : ZMod p) = 0
  · simp [hz, ha.ne', hb.ne']
  · have h := ZMod.pow_card_sub_one_eq_one hz
    rw [pow_eq_pow_mod a h, pow_eq_pow_mod b h, show a % (p-1) = b % (p-1) from hab]

theorem dvd_at_multiple {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : 2 < m)
    (hd : p-1 ∣ m) :
    (p : ℤ) ∣ (eulerQuarter (m-2)).num ↔ (p : ℤ) ∣ (eulerQuarter (p-3)).num := by
  have he : m ≡ p-1 [MOD p-1] :=
    (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  have hf := Nat.ModEq.sub_right (a := 2) (by omega) (by omega) he
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [num_period hp (by omega) (a := m-2) (b := p-3) (by omega) (by omega) hf]

def factorialGcd (r : ℕ) : ℕ := Nat.gcd r.factorial (U (r.factorial-2)).natAbs

theorem prime_dvd_factorialGcd {r p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p ∣ factorialGcd r ↔ p ≤ r ∧ (p : ℤ) ∣ (eulerQuarter (p-3)).num := by
  rw [factorialGcd, Nat.dvd_gcd_iff, hp.dvd_factorial]
  apply and_congr_right
  intro hpr
  have hh : (p:ℤ).natAbs = p := Int.natAbs_natCast p
  rw [← hh, Int.natAbs_dvd_natAbs, ← quarter_num]
  apply dvd_at_multiple hp hp3 (lt_of_lt_of_le (by omega) (Nat.self_le_factorial _))
  exact Nat.dvd_factorial (by omega) (by omega)

theorem infinite_iff_factorialGcd :
    Set.Infinite {p : ℕ | p.Prime ∧ p ≠ 2 ∧ (p : ℤ) ∣ (eulerQuarter (p-3)).num} ↔
      ∀ B : ℕ, ∃ r p : ℕ, B < p ∧ p.Prime ∧ p ∣ factorialGcd r := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h B
    obtain ⟨p, ⟨hp, _, hd⟩, hB⟩ := h (max B 3)
    have hp3 : 3 < p := by omega
    exact ⟨p, p, by omega, hp, (prime_dvd_factorialGcd hp hp3).2 ⟨le_rfl, hd⟩⟩
  · intro h B
    obtain ⟨r, p, hB, hp, hd⟩ := h (max B 3)
    have hp3 : 3 < p := by omega
    exact ⟨p, ⟨hp, by omega, ((prime_dvd_factorialGcd hp hp3).1 hd).2⟩, by omega⟩

end A245204

namespace A245204
open OMA.S_oeis_a245204 Finset

def momentResidue (n q : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => (momentResidue n q j + (-1:ℤ)^j * ((4*j+1 : ℕ)^n : ℕ)) % q

theorem momentResidue_spec (n q j : ℕ) : (momentResidue n q j : ZMod q) = (M n j : ZMod q) := by
  induction j with
  | zero => simp [M, momentResidue]
  | succ j ih =>
    simp only [momentResidue, ZMod.intCast_mod, Int.cast_add, Int.cast_mul, ih]
    simp [M, sum_range_succ]

theorem quarter_num_residue (n q : ℕ) (hq : Odd q) :
    ((eulerQuarter n).num : ZMod q) = (momentResidue n q q : ZMod q) := by
  rw [quarter_num, U_mod_odd n q hq, momentResidue_spec]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem witness_1019 : (1019 : ℤ) ∣ (eulerQuarter 1016).num := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 1019).mp
  rw [quarter_num_residue _ _ (by decide)]
  have h : momentResidue 1016 1019 1019 = 0 := by decide +kernel
  rw [h, Int.cast_zero]

end A245204

namespace A245204
open OMA.S_oeis_a245204 Finset Polynomial

noncomputable def L : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum (fun n => (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (eulerQuarter n))

theorem L_pow (n : ℕ) : L (X ^ n) = eulerQuarter n := by
  rw [← monomial_one_right_eq_X_pow, L, Polynomial.lsum_apply, sum_monomial_index] <;> simp

theorem L_pow_shift (n : ℕ) :
    L ((1 + X)^n) + L (X^n) = 2 * (1/4:ℚ)^n := by
  have h := congrArg L (one_add_X_pow_sub_X_pow (S := ℚ) n)
  simp only [map_sub, map_sum, L_pow] at h
  have hs (k : ℕ) : L (n.choose k • X^k) = (n.choose k : ℚ) * eulerQuarter k := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, map_smul, L_pow, smul_eq_mul]
  simp_rw [hs] at h
  rw [L_pow]
  linarith [quarter_rec n]

theorem L_shift (f : ℚ[X]) :
    L (f.comp (1+X) + f) = 2 * f.eval (1/4) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, add_comp, eval_add] at *
    linarith
  | monomial n a =>
    rw [← smul_X_eq_monomial, smul_comp, eval_smul, X_pow_comp, ← smul_add, map_smul,
      map_add, L_pow_shift, eval_pow, eval_X, smul_eq_mul, smul_eq_mul]
    ring

end A245204

namespace A245204
open OMA.S_oeis_a245204 Finset Polynomial

theorem bernoulli_difference (n : ℕ) :
    (n+1 : ℚ) * eulerQuarter n = 2^(n+1) *
      ((Polynomial.bernoulli (n+1)).eval (5/8) - (Polynomial.bernoulli (n+1)).eval (1/8)) := by
  let b := Polynomial.bernoulli (n+1)
  let t : ℚ[X] := C (1/2 : ℚ) * X
  let s : ℚ[X] := C (1/2 : ℚ) * (1+X)
  have hts : t.comp (1+X) = s := by simp [t,s]
  have hss : s.comp (1+X) = 1+t := by
    have hh : C (1/2 : ℚ) + C (1/2) = (1 : ℚ[X]) := by rw [← map_add]; norm_num
    simp only [s, t, mul_comp, C_comp, add_comp, one_comp, X_comp]
    linear_combination hh
  have hb : b.comp (1+t) = b.comp t + (n+1) • t^n := by
    have h := congrArg (fun f : ℚ[X] => f.comp t) (bernoulli_comp_one_add_X (n+1))
    simpa [b, comp_assoc, add_comp, smul_comp] using h
  have h := L_shift (b.comp s - b.comp t)
  have hpoly : (b.comp s - b.comp t).comp (1+X) + (b.comp s-b.comp t) = (n+1) • t^n := by
    rw [sub_comp, comp_assoc, comp_assoc, hts, hss, hb]
    abel
  rw [hpoly, ← Nat.cast_smul_eq_nsmul ℚ, map_smul, smul_eq_mul] at h
  have ht : L (t^n) = (1/2:ℚ)^n * eulerQuarter n := by
    dsimp only [t]
    rw [mul_pow, ← map_pow, C_mul', map_smul, smul_eq_mul, L_pow]
  rw [ht] at h
  norm_num [b, s, t, eval_comp] at h
  have hpow : (2:ℚ)^n * (1/2:ℚ)^n = 1 := by rw [← mul_pow]; norm_num
  rw [pow_succ]
  linear_combination (2:ℚ)^n*h - ((n:ℚ)+1)*eulerQuarter n*hpow

end A245204

namespace A245204
open OMA.S_oeis_a245204 Polynomial

/-- The conductor-eight generalized Bernoulli value at positive index n+1 for χ₋₈. -/
noncomputable def BminusEight (n : ℕ) : ℚ :=
  8^n * ((Polynomial.bernoulli (n+1)).eval (1/8) +
         (Polynomial.bernoulli (n+1)).eval (3/8) -
         (Polynomial.bernoulli (n+1)).eval (5/8) -
         (Polynomial.bernoulli (n+1)).eval (7/8))

theorem BminusEight_even {n : ℕ} (hn : Even n) :
    BminusEight n = -((n+1:ℚ) * U n) := by
  have hodd : Odd (n+1) := hn.add_odd odd_one
  have h₅ := bernoulli_eval_one_sub (n+1) (3/8)
  have h₇ := bernoulli_eval_one_sub (n+1) (1/8)
  norm_num [hodd.neg_one_pow] at h₅ h₇
  have h := bernoulli_difference n
  rw [← scale_quarter, BminusEight, h₅, h₇]
  rw [h₅, pow_succ] at h
  have hp : (4:ℚ)^n * 2^n = 8^n := by rw [← mul_pow]; norm_num
  linear_combination (4:ℚ)^n*h -
    2 * ((Polynomial.bernoulli (n+1)).eval (1/8) +
         (Polynomial.bernoulli (n+1)).eval (3/8)) * hp

theorem divided_BminusEight {n : ℕ} (hn : Even n) :
    -BminusEight n / (n + 1) = ((eulerQuarter n).num : ℚ) := by
  rw [BminusEight_even hn, neg_neg, quarter_num]
  field_simp

end A245204

namespace A245204
open OMA.S_oeis_a245204 Finset Polynomial

noncomputable def translatedMoment (n : ℕ) (a : ℤ) : ℚ := L ((C 4 * X + C (a : ℚ))^n)

theorem translated_pair (n : ℕ) (a : ℤ) :
    translatedMoment n a + translatedMoment n (a+4) = 2 * (1+(a:ℚ))^n := by
  let f : ℚ[X] := (C 4 * X + C (a:ℚ))^n
  have h := L_shift f
  have he : f.comp (1+X) = (C 4 * X + C ((a+4:ℤ):ℚ))^n := by
    simp only [f, pow_comp, add_comp, mul_comp, C_comp, X_comp,
      Int.cast_add, Int.cast_ofNat, map_add]
    ring
  rw [map_add, he] at h
  norm_num [f] at h
  simpa [translatedMoment, add_comm] using h

theorem translated_expansion (n : ℕ) (a : ℤ) :
    translatedMoment n a = ∑ k ∈ range (n+1), ((n.choose k : ℤ) * a^(n-k) * U k : ℤ) := by
  rw [translatedMoment, add_pow, map_sum, Int.cast_sum]
  apply sum_congr rfl
  intro k hk
  rw [mul_pow, ← map_pow, ← map_pow]
  have he : C ((4:ℚ)^k) * X^k * C ((a:ℚ)^(n-k)) * (n.choose k : ℚ[X]) =
      C ((4:ℚ)^k*(a:ℚ)^(n-k)*(n.choose k : ℚ)) * X^k := by
    simp [map_mul]
    ring
  rw [he, C_mul', map_smul, smul_eq_mul, L_pow]
  push_cast
  rw [← scale_quarter]
  ring

def centered (n q : ℕ) : ℤ := ∑ j ∈ range q, (-1:ℤ)^j*(4*j+1-2*q : ℤ)^n

theorem centered_endpoints (n q : ℕ) (hq : Odd q) :
    (2 : ℚ) * centered n q =
      translatedMoment n (-(2*q : ℤ)) + translatedMoment n (2*q) := by
  let f (j : ℕ) := translatedMoment n (4*j-2*q)
  have ht (k : ℕ) : ∑ j ∈ range k, (-1:ℚ)^j*(f j + f (j+1)) = f 0 - (-1:ℚ)^k*f k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
  have hs (j : ℕ) : f j + f (j+1) = 2 * ((4*j+1-2*q : ℤ):ℚ)^n := by
    dsimp only [f]
    rw [show 4*((j+1:ℕ):ℤ)-2*q = (4*j-2*q)+4 by push_cast; ring, translated_pair]
    push_cast
    ring
  have hb := ht q
  simp_rw [hs] at hb
  rw [hq.neg_one_pow] at hb
  simp only [f, Nat.cast_zero, mul_zero, zero_sub, neg_one_mul, sub_neg_eq_add] at hb
  rw [show (4*(q:ℤ)-2*q) = 2*q by ring] at hb
  rw [← hb, centered, Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  push_cast
  ring

end A245204

namespace A245204
open OMA.S_oeis_a245204 Finset

theorem centered_error_term {q d : ℕ} (hd : 0 < d) :
    2*(q:ℤ)^2 ∣ (-(2*q : ℤ))^d + (2*q : ℤ)^d := by
  rcases d.even_or_odd with he | ho
  · rw [he.neg_pow]
    have h2 : 2 ≤ d := by obtain ⟨t, ht⟩ := he; omega
    rw [show d = 2+(d-2) by omega, pow_add]
    exact ⟨4*(2*q : ℤ)^(d-2), by ring⟩
  · simp [ho.neg_pow]

theorem centered_congruence (n q : ℕ) (hq : Odd q) : (q:ℤ)^2 ∣ centered n q - U n := by
  have hb := centered_endpoints n q hq
  simp only [translated_expansion] at hb
  have hi : 2 * centered n q =
      (∑ k ∈ range (n+1), (n.choose k : ℤ)*(-(2*q:ℤ))^(n-k)*U k) +
      (∑ k ∈ range (n+1), (n.choose k : ℤ)*(2*q:ℤ)^(n-k)*U k) := by exact_mod_cast hb
  rw [← sum_add_distrib, sum_range_succ] at hi
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hi
  have hd : (2*(q:ℤ)^2) ∣ 2*(centered n q - U n) := by
    rw [show 2*(centered n q - U n) = ∑ k ∈ range n,
        ((n.choose k : ℤ)*(-(2*q:ℤ))^(n-k)*U k + (n.choose k : ℤ)*(2*q:ℤ)^(n-k)*U k) by
          linarith [hi]]
    apply dvd_sum
    intro k hk
    obtain ⟨a, ha⟩ := centered_error_term (q := q) (d := n-k) (by have := mem_range.mp hk; omega)
    exact ⟨(n.choose k : ℤ)*a*U k, by linear_combination (n.choose k : ℤ)*U k*ha⟩
  exact (mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)).mp hd

theorem num_mod_centered (n q : ℕ) (hq : Odd q) :
    ((eulerQuarter n).num : ZMod (q^2)) = (centered n q : ZMod (q^2)) := by
  rw [quarter_num, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact_mod_cast centered_congruence n q hq

end A245204

namespace A245204
open OMA.S_oeis_a245204 Finset

theorem zero_at_full_exponent {p j n : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hj : j < p)
    (he : Even j) (hz : (4*j+1 : ZMod p) = 0) (hn : 0 < n) (hper : p-1 ∣ n) :
    (p : ℤ) ∣ (eulerQuarter n).num := by
  have : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two h2
  have hn' := (Nat.modEq_zero_iff_dvd.mpr hper).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  have hp1 := hp.one_lt
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [num_period hp h2 hn (by omega) hn', num_mod_moment _ _ ho]
  have hfour : (4 : ZMod p) ≠ 0 := by
    have ht : (2 : ZMod p) ≠ 0 := by
      intro hh
      have h := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hh)
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h <;> omega
    rw [show (4:ZMod p)=2*2 by norm_num]
    exact mul_ne_zero ht ht
  have hs (k : ℕ) (hk : k ∈ range p) :
      (-1:ZMod p)^k * (4*k+1 : ZMod p)^(p-1) =
      (-1:ZMod p)^k - (if k = j then (-1:ZMod p)^k else 0) := by
    by_cases hkj : k=j
    · subst k
      simp [hz, show p-1 ≠ 0 by omega]
    · have hne : (4*k+1 : ZMod p) ≠ 0 := by
        intro h
        have hc : (4:ZMod p)*k = 4*j := add_right_cancel (h.trans hz.symm)
        have heq : (k:ZMod p) = j := mul_left_cancel₀ hfour hc
        exact hkj (((ZMod.natCast_eq_natCast_iff _ _ _).mp heq).eq_of_lt_of_lt (mem_range.mp hk) hj)
      simp [ZMod.pow_card_sub_one_eq_one hne, hkj]
  rw [sum_congr rfl hs, sum_sub_distrib, sum_ite_eq', if_pos (mem_range.mpr hj),
      he.neg_one_pow, neg_one_geom_sum, if_neg (by rw [Nat.even_iff, Nat.odd_iff.mp ho]; decide), sub_self]

theorem triple_prime_divides {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h8 : p ≡ 1 [MOD 8]) :
    ((3*p : ℕ):ℤ) ∣ (eulerQuarter (3*p-3)).num := by
  change p % 8 = 1 at h8
  have hj : 4*(p/4)+1 = p := by omega
  have hz : (4*(p/4 : ℕ)+1 : ZMod p) = 0 := by
    have h := congrArg (fun m : ℕ => (m : ZMod p)) hj
    simpa using h
  have hn : 3*p-3 = (p-1)*3 := by omega
  have hd := zero_at_full_exponent hp (by omega) (j := p/4) (by omega)
    (Nat.even_iff.mpr (by omega)) hz (n := 3*p-3) (by omega) ⟨3, hn⟩
  have h3 : (3:ℤ) ∣ (eulerQuarter (3*p-3)).num := by
    apply zero_at_full_exponent (p := 3) (j := 2) Nat.prime_three (by decide)
      (by decide) (by decide) (by decide) (by omega)
    exact ⟨(3*p-3)/2, by omega⟩
  have hc := ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).isCoprime
  exact_mod_cast hc.mul_dvd h3 hd

theorem infinite_composite_diagonal :
    Set.Infinite {m : ℕ | Odd m ∧ ¬ m.Prime ∧ (m : ℤ) ∣ (eulerQuarter (m-3)).num} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,hp,hB,h8⟩ := Nat.exists_prime_gt_modEq_one (k := 8) (max B 3) (by decide)
  exact ⟨3*p, ⟨(by decide : Odd 3).mul (hp.odd_of_ne_two (by omega)),
    Nat.not_prime_mul (by decide) (by omega), triple_prime_divides hp (by omega) h8⟩, by omega⟩

end A245204

namespace A245204
open OMA.S_oeis_a245204 Finset

def digitExponent : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * digitExponent bs + b.toNat

def binaryResidue (q : ℕ) (x : ℤ) : List Bool → ℤ
  | [] => 1
  | b :: bs => ((binaryResidue q x bs)^2 * (if b then x else 1)) % q

theorem binaryResidue_spec (q : ℕ) (x : ℤ) (bs : List Bool) :
    (binaryResidue q x bs : ZMod q) = (x : ZMod q)^digitExponent bs := by
  induction bs with
  | nil => simp [binaryResidue, digitExponent]
  | cons b bs ih =>
    cases b <;> simp [binaryResidue, ZMod.intCast_mod, ih, digitExponent, pow_add,
      mul_comm 2 (digitExponent bs), pow_mul]

def centeredResidue (q : ℕ) (bs : List Bool) : ℕ → ℤ
  | 0 => 0
  | j+1 => (centeredResidue q bs j + (-1:ℤ)^j *
      binaryResidue (q^2) (4*j+1-2*q) bs) % ((q:ℤ)^2)

theorem centeredResidue_spec (q : ℕ) (bs : List Bool) (j : ℕ) :
    (centeredResidue q bs j : ZMod (q^2)) =
      ∑ r ∈ range j, (-1:ZMod (q^2))^r * (4*r+1-2*q : ZMod (q^2))^digitExponent bs := by
  induction j with
  | zero => simp [centeredResidue]
  | succ j ih =>
    rw [centeredResidue, ← Nat.cast_pow, ZMod.intCast_mod, sum_range_succ]
    push_cast
    rw [ih, binaryResidue_spec]
    push_cast
    rfl

theorem num_mod_centeredResidue {n q : ℕ} (hq : Odd q) (bs : List Bool)
    (hn : digitExponent bs = n) :
    ((eulerQuarter n).num : ZMod (q^2)) = (centeredResidue q bs q : ZMod (q^2)) := by
  rw [num_mod_centered n q hq, centeredResidue_spec, hn, centered]
  push_cast
  rfl

end A245204

namespace A245204
open OMA.S_oeis_a245204

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1600000 in
theorem residue_1016_mod_1019_sq :
    ((eulerQuarter 1016).num : ZMod (1019^2)) = 524785 := by
  let bs := [false, false, false, true, true, true, true, true, true, true]
  rw [num_mod_centeredResidue (q := 1019) (by decide) bs (by decide +revert)]
  have he : centeredResidue 1019 bs 1019 = 524785 := by decide +revert +kernel
  rw [he]
  rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1600000 in
theorem residue_2034_mod_1019_sq :
    ((eulerQuarter 2034).num : ZMod (1019^2)) = 614457 := by
  let bs := [false, true, false, false, true, true, true, true, true, true, true]
  rw [num_mod_centeredResidue (q := 1019) (by decide) bs (by decide +revert)]
  have he : centeredResidue 1019 bs 1019 = 614457 := by decide +revert +kernel
  rw [he]
  rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1600000 in
theorem residue_1037340_mod_1019_sq :
    ((eulerQuarter 1037340).num : ZMod (1019^2)) = 435113 := by
  let bs := [false, false, true, true, true, false, false, false, false, false, true, false, true, false, true, true, true, true, true, true]
  rw [num_mod_centeredResidue (q := 1019) (by decide) bs (by decide +revert)]
  have he : centeredResidue 1019 bs 1019 = 435113 := by decide +revert +kernel
  rw [he]
  rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1600000 in
theorem residue_195454_mod_1019_sq :
    ((eulerQuarter 195454).num : ZMod (1019^2)) = 0 := by
  let bs := [false, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, false, true]
  rw [num_mod_centeredResidue (q := 1019) (by decide) bs (by decide +revert)]
  have he : centeredResidue 1019 bs 1019 = 0 := by decide +revert +kernel
  rw [he]
  rfl

end A245204
