import Work

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def otherMass (d : ℕ) : ℕ := if d = 4 ∨ d = 8 then 0 else d

theorem denominator_pos (ds : List ℕ) : 0 < (ds.map Nat.factorial).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.factorial_pos d

theorem denominator_valuation_bound (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map otherMass).sum + 12 * (ds.map Nat.factorial).prod.factorization 2 ≤
      9 * ds.sum + 12 * (ds.map Nat.factorial).prod.factorization 5 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have h := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    have hd' := hd d List.mem_cons_self
    have h₁ : otherMass d + 12 * d.factorial.factorization 2 ≤
        9*d + 12 * d.factorial.factorization 5 := by
      interval_cases d <;> decide +kernel
    simp only [List.map_cons, List.sum_cons, List.prod_cons,
      Nat.factorization_mul d.factorial_ne_zero (denominator_pos ds).ne', Finsupp.add_apply]
    omega

theorem fixed_valuation_bound {n : ℕ} (hn : a n = n) :
    let ds := Nat.digits 10 n
    let s := ds.sum
    (ds.map otherMass).sum + 3*(Nat.digits 5 s).sum + 12*n.factorization 5 ≤
      12*(Nat.digits 2 s).sum + 12*n.factorization 2 := by
  let ds := Nat.digits 10 n
  let s := ds.sum
  let q := (ds.map Nat.factorial).prod
  have hp : n*q = s.factorial := fixed_product hn
  have hn' : n ≠ 0 := by
    rintro rfl
    simp [a] at hn
  have hfac (p : ℕ) : n.factorization p + q.factorization p = s.factorial.factorization p := by
    rw [← hp, Nat.factorization_mul hn' (denominator_pos ds).ne', Finsupp.add_apply]
  have h₂ := hfac 2
  have h₅ := hfac 5
  have h := denominator_valuation_bound ds (fun _ hx => Nat.digits_lt_base (by decide) hx)
  change _ + 12*q.factorization 2 ≤ 9*s + 12*q.factorization 5 at h
  have e₂ := Nat.sub_one_mul_factorization_factorial (n := s) Nat.prime_two
  have e₅ := Nat.sub_one_mul_factorization_factorial (n := s) Nat.prime_five
  have hs₂ : (Nat.digits 2 s).sum ≤ s := Nat.digit_sum_le _ _
  have hs₅ : (Nat.digits 5 s).sum ≤ s := Nat.digit_sum_le _ _
  change (ds.map otherMass).sum + 3*(Nat.digits 5 s).sum + 12*n.factorization 5 ≤ 12*(Nat.digits 2 s).sum + 12*n.factorization 2
  omega

theorem shifted_valuation (p m t : ℕ) (hm : 0 < m)
    (hp : (10 : ℕ).factorization p = 1) :
    (10^t*m).factorization p = t + m.factorization p := by
  rw [Nat.factorization_mul (by positivity) hm.ne', Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, hp, nsmul_eq_mul, Nat.mul_one, Nat.cast_id]

theorem stripped_valuation_bound (m t : ℕ) (hm : 0 < m) (hn : a (10^t*m) = 10^t*m) :
    let ds := Nat.digits 10 m
    (ds.map otherMass).sum + 3*(Nat.digits 5 ds.sum).sum + 12*m.factorization 5 ≤
      12*(Nat.digits 2 ds.sum).sum + 12*m.factorization 2 := by
  have h := fixed_valuation_bound hn
  dsimp only at h ⊢
  rw [trailing_digits m t hm, shifted_valuation 2 m t hm (by decide +kernel),
    shifted_valuation 5 m t hm (by decide +kernel)] at h
  simp [otherMass] at h ⊢
  omega

theorem binary_sum_large (s : ℕ) (hs : 64 ≤ s) : 12*(Nat.digits 2 s).sum < s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 128
    · have table : ∀ i : Fin 64, 12 * (Nat.digits 2 (64+i.val)).sum < 64+i.val := by
        decide +kernel
      simpa [Nat.add_sub_of_le hs] using table ⟨s-64, by omega⟩
    · have hh := ih (s/2) (by omega) (by omega)
      rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < s), List.sum_cons]
      omega

theorem digit_sum_obstruction (s : ℕ) (hs : 45 ≤ s) :
    12*(Nat.digits 2 s).sum < s + 3*(Nat.digits 5 s).sum := by
  by_cases h : s < 64
  · have table : ∀ i : Fin 19, 12*(Nat.digits 2 (45+i.val)).sum <
        (45+i.val) + 3*(Nat.digits 5 (45+i.val)).sum := by decide +kernel
    simpa [Nat.add_sub_of_le hs] using table ⟨s-45, by omega⟩
  · have := binary_sum_large s (by omega)
    omega

theorem sum_otherMass {ds : List ℕ} (h₄ : 4 ∉ ds) (h₈ : 8 ∉ ds) :
    (ds.map otherMass).sum = ds.sum := by
  have h : ds.map otherMass = ds.map id := by
    apply List.map_congr_left
    intro d hd
    have h₄' : d ≠ 4 := by rintro rfl; contradiction
    have h₈' : d ≠ 8 := by rintro rfl; contradiction
    simp [otherMass, h₄', h₈']
  simp [h]

theorem odd_sum_lt (m t : ℕ) (hm : 0 < m) (hodd : ¬ 2 ∣ m)
    (h₄ : 4 ∉ Nat.digits 10 m) (h₈ : 8 ∉ Nat.digits 10 m) (hn : a (10^t*m) = 10^t*m) :
    (Nat.digits 10 m).sum < 45 := by
  have h := stripped_valuation_bound m t hm hn
  dsimp only at h
  rw [sum_otherMass h₄ h₈, Nat.factorization_eq_zero_of_not_dvd hodd] at h
  by_contra! hs
  have := digit_sum_obstruction _ hs
  omega

end OMA.DecimalMultinomial
