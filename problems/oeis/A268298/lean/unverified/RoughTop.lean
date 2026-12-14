import LargeWindow
open Finset OMA.S_oeis_a268298
namespace A268298

theorem rough_top {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (hd : 256 ≤ M.minFac)
    (hl : 2*M < 3*3^(k+1)) (he : a (3^k*M)=1) :
    2*(M/M.minFac) < M+1-3^(k+1) ∧ 2*(M+1-3^(k+1))<5*(M/M.minFac) := by
  let Q := M/M.minFac
  let d := M.minFac
  have ho := odd_of_large_minFac (by omega : 20 ≤ M.minFac)
  have ht : 3^(k+1)<M := by
    rcases lt_trichotomy (3^(k+1)) M with h|h|h
    · exact h
    · exact (h3 (by rw [← h];exact dvd_pow_self _ (by omega))).elim
    exact (high_odd hM h3 ho h he).elim
  have heq : Q*d=M := Nat.div_mul_cancel (Nat.minFac_dvd _)
  have hq1 : 1 < Q := by
    by_contra! h
    have hq : Q=1 := by
      have := Nat.div_pos (Nat.minFac_le (by omega : 0 < M)) (Nat.minFac_pos M)
      change 0 < Q at this;omega
    rw [hq,one_mul] at heq
    have hp : M.Prime := heq ▸ (Nat.minFac_prime hM.ne')
    exact prime_cofactor hp (fun h => h3 (by rw [h])) k he
  have hq := Nat.minFac_le_of_dvd hq1 (show Q ∣ M from ⟨d,heq.symm⟩)
  change d ≤ Q at hq
  change 256 ≤ d at hd
  have h256 : 256*Q ≤ M := by rw [← heq,mul_comm Q];exact Nat.mul_le_mul_right Q hd
  have h := separated_window ho h3 (mul_one M) heq
    (Or.inr ⟨mul_one (3^(k+1)),rfl⟩) (min_eq_right (show Q ≤ 3^(k+1)*d by
      have := Nat.le_mul_of_pos_right (3^(k+1)) (by omega : 0 < d);omega))
    (by omega) (by omega) h256 ht (by
      intro x y hxy hx hx'
      have hy : 1 < y := by
        by_contra! h
        interval_cases y <;> simp only [mul_zero,mul_one] at hxy <;> omega
      have hxQ : x ≤ Q := (proper_divisor hxy hy).1
      exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_ne hxQ hx')) he
  exact ⟨h.2.2 (by nlinarith),h.2.1⟩
#print axioms rough_top
