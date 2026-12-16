import Balance
import Growth

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem three_deep_fixed {n : ℕ} (hn : a n = n) :
    let s := decimalSum n
    s/27+s/81+s/243 ≤ n.factorization 3 := by
  let ds := Nat.digits 10 n
  let s := ds.sum
  have hv (j : ℕ) :
      j.factorial.factorization 3 = j/3 + (j/3).factorial.factorization 3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Nat.factorization_def j.factorial Nat.prime_three, Nat.factorization_def (j/3).factorial Nat.prime_three]
    rw [← padicValNat_mul_div_factorial (p := 3) j,padicValNat_factorial_mul,Nat.add_comm]
  have e₀ := hv s
  have e₁ := hv (s/3)
  have e₂ := hv (s/9)
  have e₃ := hv (s/27)
  have e₄ := hv (s/81)
  norm_num [Nat.div_div_eq_div_mul] at e₁ e₂ e₃ e₄
  have hd := denominator_three ds (fun _ hx => Nat.digits_lt_base (by decide) hx)
  change _ ≤ s/3+s/9 at hd
  have ne : n ≠ 0 := by rintro rfl; simp [a] at hn
  have he : n*(ds.map Nat.factorial).prod = s.factorial := fixed_product hn
  have hfac : s.factorial.factorization 3 =
      n.factorization 3 + (ds.map Nat.factorial).prod.factorization 3 := by
    rw [← he,Nat.factorization_mul ne (denominator_pos ds).ne',Finsupp.add_apply]
  change s/27+s/81+s/243 ≤ n.factorization 3
  omega

theorem val_gap (s : ℕ) (hs : 279 ≤ s) :
    s.factorization 3+12 ≤ s/27+s/81+s/243 := by
  by_cases hb : s < 540
  · have ht : ∀ j : Fin 261, (279+j.val).factorization 3+12 ≤
        (279+j.val)/27+(279+j.val)/81+(279+j.val)/243 := by decide +kernel
    simpa [Nat.add_sub_of_le hs] using ht ⟨s-279,by omega⟩
  have hl (s : ℕ) (hs : 540 ≤ s) : s < 3^(s/27-11) := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      by_cases hb : s < 567
      · have he : 3^9 ≤ 3^(s/27-11) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · obtain ⟨v,rfl⟩ : ∃ v, s = v+27 := ⟨s-27,by omega⟩
        have h := ih v (by omega) (by omega)
        rw [show (v+27)/27-11 = v/27-11+1 by rw [Nat.add_div_right _ (by decide)]; omega,pow_succ]
        omega
  have hpow := Nat.le_of_dvd (by omega : 0 < s) (Nat.ordProj_dvd s 3)
  change 3^s.factorization 3 ≤ s at hpow
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (hpow.trans_lt (hl s (by omega)))
  omega

theorem extra_three {n : ℕ} (hn : a n = n) (hs : 279 ≤ decimalSum n) :
    (decimalSum n).factorization 3+12 ≤ n.factorization 3 :=
  (val_gap _ hs).trans (three_deep_fixed hn)

def geometric (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => 1+B*geometric B r

theorem geometric_pos (B r : ℕ) (hr : 0 < r) : 0 < geometric B r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp [geometric]

theorem geometric_mul (B r : ℕ) (hB : 0 < B) : (B-1)*geometric B r+1 = B^r := by
  induction r with
  | zero => simp [geometric]
  | succ r ih =>
    rw [pow_succ,← ih,geometric]
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

theorem geometric_val_three (b r : ℕ) (hb : 0 < b) (hr : 0 < r) :
    (geometric (10^b) r).factorization 3 = r.factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let B := 10^b
  have hB : 1 < B := Nat.one_lt_pow hb.ne' (by decide)
  have hmod : B%3=1 := by simp [B,Nat.pow_mod (10 : ℕ) b 3]
  have h := padicValNat.pow_sub_pow (p:=3) (x:=B) (y:=1) (by decide) hB (by omega) (by omega) hr.ne'
  have hg : B^r-1=(B-1)*geometric B r := by have := geometric_mul B r (by omega); omega
  rw [one_pow,hg,padicValNat.mul (by omega : B-1≠0) (geometric_pos B r hr).ne'] at h
  change (geometric B r).factorization 3 = r.factorization 3
  simp only [Nat.factorization_def _ Nat.prime_three]
  exact Nat.add_left_cancel h

theorem periodic_sum (b U r : ℕ) (hU : U < 10^b) :
    decimalSum (U*geometric (10^b) r) = decimalSum U*r := by
  induction r with
  | zero => simp [geometric,decimalSum]
  | succ r ih =>
    rw [geometric,show U*(1+10^b*geometric (10^b) r)=U+10^b*(U*geometric (10^b) r) by ring]
    have h := decimalSum_split (U+10^b*(U*geometric (10^b) r)) b
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hU,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hU,Nat.zero_add,ih] at h
    rw [Nat.mul_succ]
    omega

theorem periodic_valuation (b U r t : ℕ) (hb : 0 < b) (hU : 0 < U) (hr : 0 < r) :
    (10^t*(U*geometric (10^b) r)).factorization 3 = U.factorization 3+r.factorization 3 := by
  have hp := geometric_pos (10^b) r hr
  have he : (10^t).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hh => (by decide : ¬3 ∣ 10) (Nat.prime_three.dvd_of_dvd_pow hh))
  rw [Nat.factorization_mul (by positivity : 10^t ≠ 0) (Nat.mul_pos hU hp).ne',Finsupp.add_apply,
    he,zero_add,Nat.factorization_mul hU.ne' hp.ne',Finsupp.add_apply,geometric_val_three b r hb hr]

theorem block_obstruction {b U r t : ℕ} (hb : 0 < b) (hU : 0 < U) (hB : U < 10^b)
    (hr : 0 < r) (hyp : U.factorization 3 ≤ (decimalSum U).factorization 3+11)
    (hn : a (10^t*(U*geometric (10^b) r))=10^t*(U*geometric (10^b) r)) :
    decimalSum (10^t*(U*geometric (10^b) r)) < 279 := by
  by_contra! hs
  have h := extra_three hn hs
  have hm : 0 < U*geometric (10^b) r := Nat.mul_pos hU (geometric_pos _ r hr)
  have hsum : decimalSum (10^t*(U*geometric (10^b) r)) = decimalSum U*r := by
    simpa [decimalSum,trailing_digits _ _ hm] using periodic_sum b U r hB
  have hUs : 0 < decimalSum U := base_sum_positive hU
  rw [hsum,Nat.factorization_mul hUs.ne' hr.ne',Finsupp.add_apply,periodic_valuation b U r t hb hU hr] at h
  omega

end OMA.DecimalMultinomial
#print axioms OMA.DecimalMultinomial.block_obstruction
