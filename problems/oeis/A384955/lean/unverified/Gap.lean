import Near
import Growth

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

/-- Positions since the last nonzero digit are counted by the second argument. -/
def boundedZeroRuns (q : ℕ) : ℕ → List ℕ → Bool
  | t, [] => decide (t ≤ q)
  | t, d::ds => decide (t ≤ q) &&
      (if d = 0 then boundedZeroRuns q (t+1) ds else boundedZeroRuns q 0 ds)

theorem zeros_under_run_bound {q t : ℕ} {ds : List ℕ} (h : boundedZeroRuns q t ds = true) :
    ds.count 0+t ≤ q*(total nonzeroPlace ds+1) := by
  induction ds generalizing t with
  | nil => simpa [boundedZeroRuns,total] using h
  | cons d ds ih =>
    simp only [boundedZeroRuns,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hd : d = 0
    · subst d
      have hh := ih (t := t+1) (by simpa using h.2)
      simpa [total,nonzeroPlace,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
    · have hh := ih (t := 0) (by simpa [hd] using h.2)
      have hs : total nonzeroPlace (d::ds) = total nonzeroPlace ds+1 := by
        simp [total,nonzeroPlace,hd,Nat.add_comm]
      rw [hs,show total nonzeroPlace ds+1+1 = (total nonzeroPlace ds+1)+1 from rfl,Nat.mul_add]
      simp [hd] at hh ⊢
      omega

theorem nonzeroPlace_le_sum (ds : List ℕ) : total nonzeroPlace ds ≤ ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change nonzeroPlace d+total nonzeroPlace ds ≤ d+ds.sum
    apply Nat.add_le_add _ ih
    simp [nonzeroPlace]
    split <;> omega

theorem sum_bound_from_runs {q m t : ℕ} (hm : 0 < m) (hn : a (10^t*m) = 10^t*m)
    (hr : boundedZeroRuns q 0 (Nat.digits 10 m) = true) : decimalSum m < 10^(q+4) := by
  let s := decimalSum m
  by_contra! hs
  have h := arbitrarily_sparse m t (q+1) hm hn (by rw [show q+1+3=q+4 by omega]; exact hs)
  change (q+1)*s < _ at h
  have hq := zeros_under_run_bound hr
  have hr' := nonzeroPlace_le_sum (Nat.digits 10 m)
  change _ ≤ s at hr'
  have he : q ≤ s := by
    calc
      q ≤ q+4 := by omega
      _ ≤ 10^(q+4) := (Nat.lt_pow_self (by decide : 1 < 10)).le
      _ ≤ s := hs
  have hmul := Nat.mul_le_mul_left q (Nat.succ_le_succ hr')
  rw [Nat.add_mul,Nat.one_mul] at h
  change q * (total nonzeroPlace (Nat.digits 10 m)+1) ≤ q*(s+1) at hmul
  rw [Nat.mul_add q s,Nat.mul_one] at hmul
  omega

theorem value_bound_from_runs {q m t : ℕ} (hm : 0 < m) (hn : a (10^t*m) = 10^t*m)
    (hr : boundedZeroRuns q 0 (Nat.digits 10 m) = true) : 10^t*m ≤ (10^(q+4)).factorial := by
  have hs := sum_bound_from_runs hm hn hr
  have h : a (10^t*m) ≤ (decimalSum (10^t*m)).factorial := Nat.div_le_self _ _
  rw [hn] at h
  have he : decimalSum (10^t*m) = decimalSum m := by simp [decimalSum,trailing_digits m t hm]
  rw [he] at h
  exact h.trans (Nat.factorial_le hs.le)

end OMA.DecimalMultinomial
#print axioms OMA.DecimalMultinomial.value_bound_from_runs
