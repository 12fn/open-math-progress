namespace A280443
open OEIS_A280443_H1

def scaledInteger : ℕ → ℤ
  | 0 => 1
  | n+1 => ∑ k : Fin (n+1),
      (n.descFactorial k : ℤ) * 2^k.val * (-1)^(k.val+1) * ez (k.val+1) *
        scaledInteger (n-k.val)

lemma scaledInteger_zero : scaledInteger 0 = 1 := by rw [scaledInteger]

lemma scaledInteger_succ (n : ℕ) :
    scaledInteger (n+1) = ∑ k ∈ Finset.range (n+1),
      (n.descFactorial k : ℤ) * 2^k * (-1)^(k+1) * ez (k+1) * scaledInteger (n-k) := by
  rw [scaledInteger, Fin.sum_univ_eq_sum_range (fun k =>
    (n.descFactorial k : ℤ) * 2^k * (-1)^(k+1) * ez (k+1) * scaledInteger (n-k))]

lemma ez_one : ez 1 = -1 := by norm_num [ez_succ]

lemma scaledInteger_odd (n : ℕ) : Odd (scaledInteger n) := by
  induction n with
  | zero => simp [scaledInteger_zero]
  | succ n ih =>
    rw [scaledInteger_succ, Finset.sum_range_succ']
    have hev : Even (∑ k ∈ Finset.range n,
        (n.descFactorial (k+1) : ℤ) * 2^(k+1) * (-1)^(k+1+1) * ez (k+1+1) *
          scaledInteger (n-(k+1))) := by
      apply Finset.even_sum
      intro k hk
      exact (((even_two.pow_of_ne_zero (by omega)).mul_left _).mul_right _).mul_right _ |>.mul_right _
    simpa [ez_one] using hev.add_odd ih

section Sequences
variable (E c : ℕ → ℚ)
variable (hE0 : E 0 = 1)
variable (hE : ∀ n : ℕ, 1 ≤ n →
  ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0)
variable (hc0 : c 0 = 1)
variable (hc : ∀ n : ℕ, 1 ≤ n →
  (n : ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
    (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k))
include hE0 hE hc0 hc

omit hE0 hE hc0 in
lemma c_recurrence (n : ℕ) :
    (2*(n+1) : ℚ) * c (n+1) =
      ∑ k ∈ Finset.range (n+1), (-1)^(k+1) * E (k+1) * c (n-k) := by
  have hh := hc (n+1) (by omega)
  have hi : Finset.Icc 1 (n+1) = Finset.Ico 1 (n+2) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hi, Finset.sum_Ico_eq_sum_range] at hh
  simp only [show n+2-1=n+1 by omega, Nat.add_comm 1, Nat.add_sub_add_right] at hh
  have hh2 := congrArg (fun x : ℚ => 2*x) hh
  simp only [Finset.mul_sum] at hh2
  convert hh2 using 1
  · push_cast; ring
  · apply Finset.sum_congr rfl
    intro k hk
    have hkq : (k+1 : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp


lemma scaledInteger_eq (n : ℕ) :
    (scaledInteger n : ℚ) = (2:ℚ)^n * (n.factorial:ℚ) * c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [scaledInteger_zero, hc0]
    | succ n =>
      rw [scaledInteger_succ]
      push_cast
      have hh := c_recurrence E c hc n
      have heq : (2:ℚ)^(n+1) * ((n+1).factorial:ℚ) * c (n+1) =
          (2:ℚ)^n * (n.factorial:ℚ) * ((2*(n+1):ℚ)*c (n+1)) := by
        rw [pow_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [heq, hh, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [ih (n-k) (by omega), ← E_eq_ez E hE0 hE (k+1)]
      have hf : ((n-k).factorial:ℚ) * (n.descFactorial k:ℚ) = (n.factorial:ℚ) := by
        exact_mod_cast Nat.factorial_mul_descFactorial hkn
      have hp : (2:ℚ)^k * (2:ℚ)^(n-k) = (2:ℚ)^n := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      calc
        _ = ((2:ℚ)^k * 2^(n-k)) * (((n-k).factorial:ℚ) * (n.descFactorial k:ℚ)) *
              ((-1)^(k+1) * E (k+1) * c (n-k)) := by ring
        _ = _ := by rw [hf, hp]

lemma numerator_odd (n : ℕ) : Odd (c n).num := by
  have hscale : (2^n * (n.factorial:ℤ)) ≠ 0 := by positivity
  have heq : c n = Rat.divInt (scaledInteger n) (2^n * n.factorial) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [scaledInteger_eq E c hE0 hE hc0 hc n]
    field_simp
  have hd : (c n).num ∣ scaledInteger n := heq ▸ Rat.num_dvd _ hscale
  obtain ⟨z,hz⟩ := hd
  have ho := scaledInteger_odd n
  rw [hz] at ho
  exact Int.Odd.of_mul_left ho

lemma numerator_ne_zero (n : ℕ) : (c n).num ≠ 0 := by
  have ho := numerator_odd E c hE0 hE hc0 hc n
  intro hz
  simp [hz] at ho

end Sequences
end A280443
