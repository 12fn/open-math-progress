import Mathlib
namespace OMA.A198014Work

def quadValue (a d : ℕ) : ℕ := (a^2+4*a*d+d^2+3*a+3*d+2)/6

theorem quadValue_symm (a d : ℕ) : quadValue a d = quadValue d a := by
  unfold quadValue
  congr 1
  ring

theorem quadValue_succ (a d : ℕ) :
    quadValue (a+1) (d+1) = quadValue a d + a+d+2 := by
  have hp : (a+1)^2+4*(a+1)*(d+1)+(d+1)^2+3*(a+1)+3*(d+1)+2 =
      (a^2+4*a*d+d^2+3*a+3*d+2)+6*(a+d+2) := by ring
  unfold quadValue
  omega

def rowSum (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n+1), quadValue (n-i) i

theorem rowSum_step (n : ℕ) :
    rowSum (n+2) = rowSum n + (n+1)*(n+2) + 2*quadValue 0 (n+2) := by
  unfold rowSum
  rw [show n+2+1=(n+1)+1+1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ']
  have hm : (∑ i ∈ Finset.range (n+1), quadValue (n+2-(i+1)) (i+1)) =
      (∑ i ∈ Finset.range (n+1), quadValue (n-i) i) + (n+1)*(n+2) := by
    calc
      _ = ∑ i ∈ Finset.range (n+1), (quadValue (n-i) i + (n+2)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi : i ≤ n := by simpa using Finset.mem_range.mp hi
        rw [show n+2-(i+1)=n-i+1 by omega,quadValue_succ]
        omega
      _ = _ := by simp [Finset.sum_add_distrib, mul_comm]
  rw [hm]
  simp only [Nat.sub_self, Nat.sub_zero, quadValue_symm (n+2) 0]
  ring

def predictedRow (n : ℕ) : ℕ := (2*(n+1)^3+2)/9

theorem predictedRow_step (n : ℕ) :
    predictedRow (n+2) = predictedRow n + (n+1)*(n+2) + 2*quadValue 0 (n+2) := by
  let k := n/6
  let r := n%6
  have hn : n=6*k+r := by dsimp [k,r]; omega
  have hr : r<6 := Nat.mod_lt _ (by decide)
  rw [hn]
  interval_cases r <;> norm_num [predictedRow,quadValue] <;> ring_nf <;> omega

theorem rowSum_formula (n : ℕ) : rowSum n = (2*(n+1)^3+2)/9 := by
  change rowSum n = predictedRow n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<2
    · interval_cases n <;> norm_num [rowSum,quadValue,predictedRow]
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
      rw [rowSum_step, ih k (by omega), predictedRow_step]

theorem marked_arithmetic (n : ℕ) (hn : 0<n) :
    2*rowSum n + rowSum (n-1) =
      (2*n*(n+1)^2+1)/3 + (2*n+2)/3 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  simp only [Nat.add_sub_cancel, rowSum_formula]
  let k := m/6
  let r := m%6
  have hm : m=6*k+r := by dsimp [k,r]; omega
  have hr : r<6 := Nat.mod_lt _ (by decide)
  rw [hm]
  interval_cases r <;> norm_num <;> ring_nf <;> omega

theorem edge_difference (n : ℕ) (hn : 0<n) :
    quadValue 0 n = quadValue 0 (n-2) + (2*n+2)/3 := by
  by_cases hs : n<2
  · have : n=1 := by omega
    subst n
    norm_num [quadValue]
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    simp only [Nat.add_sub_cancel]
    let k := m/6
    let r := m%6
    have hm : m=6*k+r := by dsimp [k,r]; omega
    have hr : r<6 := Nat.mod_lt _ (by decide)
    rw [hm]
    interval_cases r <;> norm_num [quadValue] <;> ring_nf <;> omega

end OMA.A198014Work
