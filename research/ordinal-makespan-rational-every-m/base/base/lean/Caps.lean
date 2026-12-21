import Basic
open Finset
namespace OrdinalSched

def tick (t k : ℕ) : ℕ := if t ≤ k then 1 else 0
def b4 (i : Fin 4) (k : ℕ) : ℕ :=
  match i with
  | 0 => tick 1 k + (k-1)*5/34
  | 1 => tick 2 k + tick 7 k + tick 11 k + (k-11)*7/34
  | 2 => k*49/136
  | 3 => tick 4 k + tick 5 k + (k-5)*5/17

def b5 (i : Fin 5) (k : ℕ) : ℕ :=
  match i with
  | 0 => tick 1 k + tick 10 k + tick 19 k + tick 27 k + (k-27)/10
  | 1 => tick 2 k + (k-2)*23/150
  | 2 => tick 3 k + (k-3)*23/100
  | 3 => k*73/250
  | 4 => tick 5 k + tick 6 k + (k-6)*23/100

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem small4 : ∀ k : Fin 253, k.val ≤
    b4 0 k + b4 1 k + b4 2 k + b4 3 k := by decide +kernel
theorem small5 : ∀ k : Fin 390, k.val ≤
    b5 0 k + b5 1 k + b5 2 k + b5 3 k + b5 4 k := by decide +kernel

theorem make4 : ∃ s : Schedule 4, ∀ i k, s.c i k ≤ b4 i k := by
  apply build
  · intro i x y h
    fin_cases i <;> simp [b4, tick] <;> (try split_ifs) <;> omega
  · intro k
    simp only [Fin.sum_univ_succ, Finset.sum_empty,
      Finset.univ_eq_empty, add_zero, ← add_assoc]
    by_cases h : k < 253
    · exact small4 ⟨k,h⟩
    have e (t : ℕ) (ht : t ≤ 11) : tick t k = 1 := if_pos (by omega)
    change k ≤ b4 0 k + b4 1 k + b4 2 k + b4 3 k
    simp [b4, e _ (show 1 ≤ 11 by decide), e _ (show 2 ≤ 11 by decide),
      e _ (show 4 ≤ 11 by decide), e _ (show 5 ≤ 11 by decide),
      e _ (show 7 ≤ 11 by decide), e _ (show 11 ≤ 11 by decide)]
    omega

theorem make5 : ∃ s : Schedule 5, ∀ i k, s.c i k ≤ b5 i k := by
  apply build
  · intro i x y h
    fin_cases i <;> simp [b5, tick] <;> (try split_ifs) <;> omega
  · intro k
    simp only [Fin.sum_univ_succ, Finset.sum_empty,
      Finset.univ_eq_empty, add_zero, ← add_assoc]
    by_cases h : k < 390
    · exact small5 ⟨k,h⟩
    change k ≤ b5 0 k + b5 1 k + b5 2 k + b5 3 k + b5 4 k
    simp [b5, tick, show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega,
      show 5 ≤ k by omega, show 6 ≤ k by omega, show 10 ≤ k by omega,
      show 19 ≤ k by omega, show 27 ≤ k by omega]
    omega
end OrdinalSched
