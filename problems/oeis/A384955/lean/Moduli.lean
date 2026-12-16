import Valuation

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem denominator_three (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod.factorization 3 ≤ ds.sum/3 + ds.sum/9 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have h := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    have hd' := hd d List.mem_cons_self
    have he : d.factorial.factorization 3 = d/3+d/9 := by interval_cases d <;> decide +kernel
    simp only [List.map_cons, List.prod_cons, List.sum_cons,
      Nat.factorization_mul d.factorial_ne_zero (denominator_pos ds).ne', Finsupp.add_apply, he]
    omega

theorem factorial_three_lower (s : ℕ) : s/3 + s/9 + s/27 ≤ s.factorial.factorization 3 := by
  have hv (n : ℕ) :
      n.factorial.factorization 3 = n/3 + (n/3).factorial.factorization 3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Nat.factorization_def n.factorial Nat.prime_three, Nat.factorization_def (n/3).factorial Nat.prime_three]
    rw [← padicValNat_mul_div_factorial (p := 3) n, padicValNat_factorial_mul, Nat.add_comm]
  have e₀ := hv s
  have e₁ := hv (s/3)
  have e₂ := hv (s/9)
  norm_num [Nat.div_div_eq_div_mul] at e₁ e₂
  omega

theorem three_factor_fixed {n : ℕ} (hn : a n = n) :
    (Nat.digits 10 n).sum/27 ≤ n.factorization 3 := by
  let ds := Nat.digits 10 n
  have ne : n ≠ 0 := by rintro rfl; simp [a] at hn
  have h := factorial_three_lower ds.sum
  have hd := denominator_three ds (fun _ hx => Nat.digits_lt_base (by decide) hx)
  have he : n * (ds.map Nat.factorial).prod = ds.sum.factorial := fixed_product hn
  rw [← he, Nat.factorization_mul ne (denominator_pos ds).ne', Finsupp.add_apply] at h
  change ds.sum/27 ≤ n.factorization 3
  omega

theorem nine_dvd_sum {n : ℕ} (hn : a n = n) (hs : 54 ≤ (Nat.digits 10 n).sum) :
    9 ∣ (Nat.digits 10 n).sum := by
  have h := three_factor_fixed hn
  have ne : n ≠ 0 := by rintro rfl; simp [a] at hn
  have h₉ : 9 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) ne).mpr (by omega)
  have hm := Nat.modEq_digits_sum 9 10 (by decide) n
  change n%9 = _ at hm
  omega

end OMA.DecimalMultinomial
