import Base
namespace OMA.S_oeis_a347943

def qEulerStep (v : Array ℤ) (n : ℕ) : ℤ :=
  (if 2 ∣ n then fastECoeff (n/2) else 0) -
    ∑ i ∈ Finset.range n, v[i]?.getD 0 * fastECoeff (n-i)

def qEulerTable : ℕ → Array ℤ
  | 0 => #[]
  | n+1 => let v := qEulerTable n; v.push (qEulerStep v n)

lemma qEulerTable_size (N : ℕ) : (qEulerTable N).size = N := by
  induction N with
  | zero => rfl
  | succ n ih => simp [qEulerTable, ih]

lemma qEulerStep_correct {n : ℕ} {v : Array ℤ}
    (hv : ∀ i < n, v[i]?.getD 0 = (q i : ℤ)) :
    qEulerStep v n = (q n : ℤ) := by
  rw [q_euler_recurrence]
  unfold qEulerStep
  have he : ∀ j, fastECoeff j = eCoeff j := fun j =>
    (fastECoeff_eq j).trans (eCoeff_eq j).symm
  simp_rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hv i (Finset.mem_range.mp hi)]

lemma qEulerTable_correct {N i : ℕ} (hi : i < N) :
    (qEulerTable N)[i]?.getD 0 = (q i : ℤ) := by
  induction N generalizing i with
  | zero => omega
  | succ n ih =>
    have hs := qEulerTable_size n
    have hv : ∀ j < n, (qEulerTable n)[j]?.getD 0 = (q j : ℤ) := by
      intro j hj
      exact ih hj
    by_cases hin : i < n
    · simpa [qEulerTable, Array.getElem?_push, hs, hin, Nat.ne_of_lt hin] using ih hin
    · have hi' : i = n := by omega
      subst i
      simp only [qEulerTable, Array.getElem?_push, hs, lt_self_iff_false,
        ↓reduceIte, beq_self_eq_true, Option.getD_some]
      exact qEulerStep_correct hv

#eval (qEulerTable 201)[200]?.getD 0
end OMA.S_oeis_a347943
