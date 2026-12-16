import Work

namespace OMA.DecimalMultinomial

def decimalSum (n : ℕ) := (Nat.digits 10 n).sum

theorem decimalSum_step (n : ℕ) : decimalSum n = n%10 + decimalSum (n/10) := by
  by_cases h : n = 0
  · simp [h,decimalSum]
  · exact congrArg List.sum (Nat.digits_def' (by decide) (Nat.pos_of_ne_zero h))

theorem decimalSum_add_carry (u v c : ℕ) (hc : c ≤ 1) :
    decimalSum (u+v+c) ≤ decimalSum u + decimalSum v + c := by
  generalize he : u+v = k
  induction k using Nat.strong_induction_on generalizing u v c with
  | h k ih =>
    rw [← he]
    by_cases hk : k = 0
    · obtain rfl : u = 0 := by omega
      obtain rfl : v = 0 := by omega
      interval_cases c <;> decide
    · have ht := ih (u/10+v/10) (by omega) (u/10) (v/10) ((u%10+v%10+c)/10) (by omega) rfl
      have hq : (u+v+c)/10 = u/10 + v/10 + (u%10+v%10+c)/10 := by omega
      rw [decimalSum_step (u+v+c), decimalSum_step u, decimalSum_step v, hq]
      omega

theorem decimalSum_add (u v : ℕ) : decimalSum (u+v) ≤ decimalSum u + decimalSum v := by
  simpa using decimalSum_add_carry u v 0 (by decide)

theorem sum_of_digits (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    decimalSum (Nat.ofDigits 10 ds) = ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hh := hd d List.mem_cons_self
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    rw [Nat.ofDigits_cons, List.sum_cons, decimalSum_step]
    rw [show (d + 10 * Nat.ofDigits 10 ds)%10 = d by omega,
      show (d + 10 * Nat.ofDigits 10 ds)/10 = Nat.ofDigits 10 ds by omega, h]

theorem decimalSum_split (n k : ℕ) :
    decimalSum (n%10^k) + decimalSum (n/10^k) = decimalSum n := by
  rw [Nat.self_mod_pow_eq_ofDigits_take k n (by decide : 2 ≤ 10),
    Nat.self_div_pow_eq_ofDigits_drop k n (by decide : 2 ≤ 10)]
  rw [sum_of_digits _ (fun _ hx => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hx)),
    sum_of_digits _ (fun _ hx => Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hx)),
    ← List.sum_append, List.take_append_drop]
  rfl

def positiveResidue (n modulus : ℕ) := (n-1)%modulus + 1

theorem folded_sum_le (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    decimalSum (positiveResidue n (10^k-1)) ≤ decimalSum n := by
  let B := 10^k
  have hB : 1 < B := Nat.one_lt_pow hk.ne' (by decide)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hb : n < B
    · have h : n-1 < B-1 := by omega
      change decimalSum ((n-1)%(B-1)+1) ≤ _
      rw [Nat.mod_eq_of_lt h, Nat.sub_add_cancel hn]
    · let q := n/B
      let r := n%B
      have hq : 0 < q := Nat.div_pos (by omega) (by omega)
      have hnq : n = B*q+r := (Nat.div_add_mod n B).symm
      have he : n = (q+r)+(B-1)*q := by
        calc
          _ = B*q+r := hnq
          _ = ((B-1)+1)*q+r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ B)]
          _ = _ := by ring
      have hlt : q+r < n := by
        have : 0 < (B-1)*q := Nat.mul_pos (by omega) hq
        omega
      have hh := ih (q+r) hlt (by omega : 0 < q+r)
      have hz : positiveResidue n (B-1) = positiveResidue (q+r) (B-1) := by
        unfold positiveResidue
        rw [show n-1 = ((q+r)-1)+(B-1)*q by omega, Nat.add_mul_mod_self_left]
      change decimalSum (positiveResidue n (B-1)) ≤ _
      rw [hz]
      apply hh.trans
      have h := decimalSum_split n k
      change decimalSum r + decimalSum q = decimalSum n at h
      exact (decimalSum_add q r).trans (by omega)

end OMA.DecimalMultinomial
