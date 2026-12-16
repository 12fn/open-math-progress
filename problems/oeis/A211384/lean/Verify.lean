import Obstruction
import Mathlib.Data.Nat.PrimeFin

namespace A211384Partial
open OMA.S_oeis_a211384

def cofactorLcm (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  n.primeFactors.lcm (fun p => f (n / p))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1751c502e584d17e6c0bd53a6de6c57fe607e006/reductions/oeis-a211384.R1.H1.R1.lean#L104 (via LTS Wiki)
theorem cofactorLcm_eq {n : ℕ} (hn : 0 < n) :
    cofactorLcm a n = n.properDivisors.lcm a := by
  apply Nat.dvd_antisymm <;> apply Finset.lcm_dvd
  · intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.dvd_lcm (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self hn hp'.one_lt⟩)
  · intro d hd
    obtain ⟨⟨k, hk⟩, hlt⟩ := Nat.mem_properDivisors.mp hd
    have hk1 : k ≠ 1 := by rintro rfl; simp_all
    obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd hk1
    have heq : n = d * t * p := by rw [hk, ht]; ac_rfl
    have hp_n : p ∣ n := heq ▸ dvd_mul_left _ _
    apply dvd_trans (b := a (n / p)) _ (Finset.dvd_lcm (f := fun q => a (n / q))
      (hp.mem_primeFactors hp_n hn.ne'))
    apply term_dvd
    rw [heq, Nat.mul_div_cancel _ hp.pos]
    exact dvd_mul_right _ _

def valueFrom (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n < 3 then if n = 2 then 3 else n
  else (f (n - 1) / cofactorLcm f n + 1) * cofactorLcm f n

theorem valueFrom_correct {n : ℕ} {f : ℕ → ℕ} (h : ∀ d < n, f d = a d) :
    valueFrom f n = a n := by
  unfold valueFrom
  split <;> rename_i hn
  · interval_cases n <;> rfl
  · have hL : cofactorLcm f n = cofactorLcm a n := by
      apply Finset.lcm_congr rfl
      intro p hp
      exact h _ (Nat.div_lt_self (by omega) (Nat.prime_of_mem_primeFactors hp).one_lt)
    rw [hL, cofactorLcm_eq (by omega), h _ (by omega), recurrence n (by omega)]

def checkThrough (f : ℕ → ℕ) (N : ℕ) : Bool :=
  (List.range (N+1)).all (fun i => f i == valueFrom f i)

theorem checkThrough_sound {f : ℕ → ℕ} {N : ℕ} (hc : checkThrough f N = true)
    {n : ℕ} (hn : n ≤ N) : f n = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := List.all_eq_true.mp hc n (List.mem_range.mpr (by omega))
    exact (beq_iff_eq.mp he).trans (valueFrom_correct (fun d hd => ih d hd (by omega)))

end A211384Partial
