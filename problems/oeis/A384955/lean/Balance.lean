import Half

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def penalty (d : ℕ) := 3*d - 4*delta d

theorem penalty_balance (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    total penalty ds + 4*(ds.map Nat.factorial).prod.factorization 2 =
      3*ds.sum + 4*(ds.map Nat.factorial).prod.factorization 5 := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have hb : penalty d + 4*d.factorial.factorization 2 = 3*d + 4*d.factorial.factorization 5 := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simp only [total, List.map_cons, List.prod_cons, List.sum_cons,
      Nat.factorization_mul d.factorial_ne_zero (denominator_pos ds).ne', Finsupp.add_apply] at h ⊢
    omega

theorem exact_balance {m t : ℕ} (hm : 0 < m) (hn : a (10^t*m) = 10^t*m) :
    let ds := Nat.digits 10 m
    let s := ds.sum
    total penalty ds + (Nat.digits 5 s).sum + 4*m.factorization 5 =
      4*(Nat.digits 2 s).sum + 4*m.factorization 2 := by
  let ds := Nat.digits 10 (10^t*m)
  let s := ds.sum
  let D := (ds.map Nat.factorial).prod
  have h : (10^t*m)*D = s.factorial := fixed_product hn
  have e (p : ℕ) (hf : (10 : ℕ).factorization p = 1) : t + m.factorization p + D.factorization p = s.factorial.factorization p
      := by
        rw [← h, Nat.factorization_mul (by positivity) (denominator_pos ds).ne',
            Finsupp.add_apply, shifted_valuation p m t hm hf]
  have h₂ := e 2 (by decide +kernel)
  have h₅ := e 5 (by decide +kernel)
  have hb := penalty_balance ds fun _ hx => Nat.digits_lt_base (by decide) hx
  change total penalty ds + 4*D.factorization 2 = 3*s + 4*D.factorization 5 at hb
  have e₂ := Nat.sub_one_mul_factorization_factorial (n := s) Nat.prime_two
  have e₅ := Nat.sub_one_mul_factorization_factorial (n := s) Nat.prime_five
  have l₂ := Nat.digit_sum_le 2 s
  have l₅ := Nat.digit_sum_le 5 s
  have hh : total penalty ds + (Nat.digits 5 s).sum + 4*m.factorization 5 =
      4*(Nat.digits 2 s).sum + 4*m.factorization 2 := by omega
  dsimp only [ds,s] at hh
  rw [total_shift penalty (by decide +kernel), trailing_digits m t hm] at hh
  simpa using hh

theorem penalty_of_odd (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) (ho : ds.sum%2 = 1) :
    3 ≤ total penalty ds := by
  induction ds with
  | nil => simp at ho
  | cons d ds ih =>
    have hb := hd d List.mem_cons_self
    have h : d%2 = 1 → 3 ≤ penalty d := by interval_cases d <;> decide +kernel
    simp only [List.sum_cons] at ho
    change 3 ≤ penalty d + total penalty ds
    by_cases hodd : d%2 = 1
    · have := h hodd
      omega
    · have := ih (fun _ hx => hd _ (List.mem_cons_of_mem _ hx)) (by omega)
      omega

theorem odd_even_sum_balance {m t : ℕ} (ho : m%2 = 1) (hn : a (10^t*m) = 10^t*m)
    (hs : 2 ∣ decimalSum m) :
    6 + (Nat.digits 5 (decimalSum m)).sum ≤ 4*(Nat.digits 2 (decimalSum m)).sum := by
  have hm : 0 < m := by omega
  have he := exact_balance hm hn
  dsimp only at he
  have hv : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  rw [hv] at he
  change 2 ∣ (Nat.digits 10 m).sum at hs
  have hdig := Nat.digits_def' (by decide : 1 < 10) hm
  rw [hdig, List.sum_cons] at hs
  have htail := penalty_of_odd (Nat.digits 10 (m/10))
    (fun _ hx => Nat.digits_lt_base (by decide) hx) (by omega)
  have hl : ∀ d : Fin 10, d.val % 2 = 1 → 3 ≤ penalty d.val := by decide +kernel
  have hb := hl ⟨m%10, by omega⟩ (by dsimp; omega)
  change 3 ≤ penalty (m%10) at hb
  have hp : 6 ≤ total penalty (Nat.digits 10 m) := by
    rw [hdig]
    change 6 ≤ penalty (m%10) + total penalty (Nat.digits 10 (m/10))
    omega
  unfold decimalSum
  omega

theorem base_sum_positive {b s : ℕ} (hs : 0 < s) : 0 < (Nat.digits b s).sum := by
  by_contra! hz
  have he : ∀ d ∈ Nat.digits b s, d = 0 := List.sum_eq_zero_iff.mp (by omega)
  have hrep := List.eq_replicate_iff.mpr ⟨rfl,he⟩
  have hv := Nat.ofDigits_digits b s
  rw [hrep] at hv
  simp at hv
  omega

theorem odd_sparse_binary {m t : ℕ} (ho : m%2 = 1) (hn : a (10^t*m) = 10^t*m)
    (hs : 4 ∣ decimalSum m) (hpos : 0 < decimalSum m) :
    3 ≤ (Nat.digits 2 (decimalSum m)).sum := by
  have h := odd_even_sum_balance ho hn (by omega)
  have hm := Nat.modEq_digits_sum 4 5 (by decide) (decimalSum m)
  change (decimalSum m)%4 = _ at hm
  have hp := base_sum_positive (b := 5) hpos
  omega

theorem no_odd_nine_times_power {m t k : ℕ} (ho : m%2 = 1)
    (hs : decimalSum m = 2^(k+2)*9) : a (10^t*m) ≠ 10^t*m := by
  intro hn
  have hd : 4 ∣ decimalSum m := by rw [hs, pow_add]; exact ⟨2^k*9, by ring⟩
  have h := odd_sparse_binary ho hn hd (by rw [hs]; positivity)
  rw [hs, Nat.digits_base_pow_mul (by decide) (by decide)] at h
  simp at h

end OMA.DecimalMultinomial
#print axioms OMA.DecimalMultinomial.no_odd_nine_times_power
