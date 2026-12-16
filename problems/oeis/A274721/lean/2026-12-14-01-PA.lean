import Check12
namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

def L (n : ℕ) := log (n.factorial : ℝ)
def T (n : ℕ) := L n + L (n/30) - L (n/2) - L (n/3) - L (n/5)

theorem log_fact (hm : m ≤ n) :
    L m = ∑ i ∈ Finset.Ioc 0 n, (↑(m/i) : ℝ) * Λ i := by
  induction m with
  | zero => simp [L]
  | succ m ih =>
    have e : (Finset.Ioc 0 n).filter (fun i => i ∣ m+1) = (m+1).divisors := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_Ioc,Nat.mem_divisors]
      constructor
      · intro h;exact ⟨h.2,by omega⟩
      · rintro ⟨h,_⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega),
          (Nat.le_of_dvd (by omega) h).trans hm⟩,h⟩
    have h : L (m+1) = L m + log (↑(m+1) : ℝ) := by
      rw [L,L,Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity)
        (by positivity),add_comm]
    rw [h,ih (by omega),← ArithmeticFunction.vonMangoldt_sum,← e,Finset.sum_filter,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.succ_div]
    split <;> simp [add_mul]

def step (x : ℕ) : ℝ :=
  x + (↑(x/30):ℝ) - ↑(x/2) - ↑(x/3) - ↑(x/5)

theorem flip_div (n i d : ℕ) : n/d/i = n/i/d := by
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm d]

theorem sum_T (n : ℕ) : T n =
    ∑ i ∈ Finset.Ioc 0 n, step (n/i) * Λ i := by
  unfold T
  rw [log_fact (le_refl n),log_fact (Nat.div_le_self n 30),log_fact (Nat.div_le_self n 2),
    log_fact (Nat.div_le_self n 3),log_fact (Nat.div_le_self n 5),← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [step,flip_div n i 30,flip_div n i 2,flip_div n i 3,flip_div n i 5]
  ring

theorem step_bound (x : ℕ) : 0 ≤ step x ∧ step x ≤ 1 ∧ (1 ≤ x → x < 6 → step x = 1) := by
  have u : x/2+x/3+x/5 ≤ x+x/30 := by omega
  have v : x+x/30 ≤ x/2+x/3+x/5+1 := by omega
  have u' : (↑(x/2):ℝ)+↑(x/3)+↑(x/5) ≤ x+↑(x/30) := by exact_mod_cast u
  have v' : (x:ℝ)+↑(x/30) ≤ ↑(x/2)+↑(x/3)+↑(x/5)+1 := by exact_mod_cast v
  refine ⟨by unfold step;linarith,by unfold step;linarith,?_⟩
  intro h1 h2
  interval_cases x <;> norm_num [step]

end
end OMA.A274721.Gap.Primes
