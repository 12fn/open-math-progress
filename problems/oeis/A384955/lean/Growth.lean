import Moduli

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem self_pow_bound (s : ℕ) : s^s ≤ 4^s*s.factorial := by
  calc
    s^s ≤ (s+1)^s := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (s+1).ascFactorial s := Nat.pow_succ_le_ascFactorial _ _
    _ = s.factorial * (s+s).choose s := Nat.ascFactorial_eq_factorial_mul_choose s s
    _ ≤ s.factorial * 2^(s+s) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = 4^s*s.factorial := by rw [← Nat.two_mul, pow_mul, Nat.mul_comm]; rfl

theorem many_internal_zeros (m t : ℕ) (hm : 0 < m) (hn : a (10^t*m) = 10^t*m) :
    let ds := Nat.digits 10 m
    ds.sum * Nat.log 10 ds.sum < 2*ds.sum + ds.sum/4 + ds.count 0 := by
  let ds := Nat.digits 10 m
  let s := ds.sum
  let z := ds.count 0
  have h := factorial_lt_with_internal_zeros m t hm hn
  change s.factorial < 10^(s+s/4+z) at h
  have hs : s ≠ 0 := by
    intro hzero
    have he : Nat.ofDigits 10 ds = 0 := by
      have h0 : ∀ d ∈ ds, d = 0 := List.sum_eq_zero_iff.mp hzero
      have he : ds = List.replicate ds.length 0 := List.eq_replicate_iff.mpr ⟨rfl,h0⟩
      rw [he]
      simp
    exact hm.ne' ((Nat.ofDigits_digits 10 m).symm.trans he)
  change s * Nat.log 10 s < 2*s+s/4+z
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
  calc
    10^(s*Nat.log 10 s) = (10^(Nat.log 10 s))^s := by rw [Nat.mul_comm, pow_mul]
    _ ≤ s^s := Nat.pow_le_pow_left (Nat.pow_log_le_self 10 hs) _
    _ ≤ 4^s*s.factorial := self_pow_bound s
    _ ≤ 10^s*s.factorial := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ < 10^s*10^(s+s/4+z) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = 10^(2*s+s/4+z) := by rw [← pow_add]; congr 1; omega

theorem arbitrarily_sparse (m t k : ℕ) (hm : 0 < m) (hn : a (10^t*m) = 10^t*m)
    (hs : 10^(k+3) ≤ (Nat.digits 10 m).sum) :
    k*(Nat.digits 10 m).sum < (Nat.digits 10 m).count 0 := by
  let s := (Nat.digits 10 m).sum
  change 10^(k+3) ≤ s at hs
  have hlog : k+3 ≤ Nat.log 10 s := Nat.le_log_of_pow_le (by decide) hs
  have h' := Nat.mul_le_mul_left s hlog
  rw [Nat.mul_add, Nat.mul_comm s k] at h'
  have h := many_internal_zeros m t hm hn
  change s * Nat.log 10 s < 2*s + s/4 + _ at h
  change k*s < _
  omega

theorem factorial_ninth (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod^9 ≤ (Nat.factorial 9)^ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hv : d.factorial^9 ≤ (Nat.factorial 9)^d := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simpa [mul_pow,pow_add] using Nat.mul_le_mul hv (ih (fun _ hx => hd _ (List.mem_cons_of_mem _ hx)))

theorem fixed_magnitude {n : ℕ} (hn : a n = n) :
    let s := (Nat.digits 10 n).sum
    s.factorial^9 ≤ n^9 * (Nat.factorial 9)^s := by
  dsimp only
  rw [← fixed_product hn, mul_pow]
  exact Nat.mul_le_mul_left _ (factorial_ninth _ fun _ hx => Nat.digits_lt_base (by decide) hx)

end OMA.DecimalMultinomial
