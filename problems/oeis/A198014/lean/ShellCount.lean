import Quadrilateral
import RowArithmetic
namespace OMA.A198014Work

def shellCount (Q : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  ((∑ i ∈ Finset.range n, Q (n-1-i) (n+1) n (i+1)) + Q 0 n n n) +
  ((∑ i ∈ Finset.range n, Q (n-1-i) n n (i+1)) + Q 0 (n-1) n n) +
  ((∑ i ∈ Finset.range (n-1), Q (n-2-i) n n (i+1)) + Q 0 (n-1) n (n-1))

theorem quadValue_zero (d : ℕ) : quadValue 0 d = (d+1)*(d+2)/6 := by
  unfold quadValue
  congr 1
  ring

namespace QuadRecurrence
variable {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : QuadRecurrence Q)
include h

theorem second_corner_quad (n : ℕ) (hn : 0<n) :
    Q 0 (n-1) n n = quadValue 0 (n-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  simpa [quadValue_zero] using h.second_corner_formula (k+1) (by omega)

theorem third_corner_quad (n : ℕ) (hn : 0<n) :
    Q 0 (n-1) n (n-1) = quadValue 0 (n-2) := by
  by_cases hs : n<2
  · have : n=1 := by omega
    subst n
    simpa [quadValue] using h.zero 0 1
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    simpa [quadValue_zero, Nat.add_assoc] using h.third_corner_formula (k+2) (by omega)

theorem first_shell_row (n : ℕ) :
    (∑ i ∈ Finset.range n, Q (n-1-i) (n+1) n (i+1)) + Q 0 n n n = rowSum n := by
  have hi : (∑ i ∈ Finset.range n, Q (n-1-i) (n+1) n (i+1)) =
      ∑ i ∈ Finset.range n, quadValue (n-i) i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi : i<n := Finset.mem_range.mp hi
    have hh := h.first_side_formula (n-1-i) (i+1) n (by omega) (by omega)
    simpa [quadValue, show n-1-i+1=n-i by omega] using hh
  rw [hi,h.equal_long_formula 0 n n (by omega) (by omega)]
  unfold rowSum
  rw [Finset.sum_range_succ]
  simp [quadValue]

theorem second_shell_row (n : ℕ) (hn : 0<n) :
    ((∑ i ∈ Finset.range n, Q (n-1-i) n n (i+1)) + Q 0 (n-1) n n) + quadValue 0 n =
      rowSum n + quadValue 0 (n-1) := by
  have hi : (∑ i ∈ Finset.range n, Q (n-1-i) n n (i+1)) =
      ∑ i ∈ Finset.range n, quadValue (n-(i+1)) (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi : i<n := Finset.mem_range.mp hi
    have hh := h.equal_long_formula (n-1-i) (i+1) n (by omega) (by omega)
    simpa [quadValue, Nat.sub_sub, Nat.add_comm] using hh
  rw [hi,h.second_corner_quad n hn]
  unfold rowSum
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero,quadValue_symm n 0]
  omega

theorem third_shell_row (n : ℕ) (hn : 0<n) :
    ((∑ i ∈ Finset.range (n-1), Q (n-2-i) n n (i+1)) + Q 0 (n-1) n (n-1)) +
        quadValue 0 (n-1) = rowSum (n-1) + quadValue 0 (n-2) := by
  have hi : (∑ i ∈ Finset.range (n-1), Q (n-2-i) n n (i+1)) =
      ∑ i ∈ Finset.range (n-1), quadValue (n-1-(i+1)) (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi : i<n-1 := Finset.mem_range.mp hi
    have hh := h.equal_long_formula (n-2-i) (i+1) n (by omega) (by omega)
    simpa [quadValue, show n-2-i=n-1-(i+1) by omega] using hh
  rw [hi,h.third_corner_quad n hn]
  unfold rowSum
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero,quadValue_symm (n-1) 0]
  omega

theorem shellCount_formula (n : ℕ) (hn : 0<n) :
    shellCount Q n = (2*n*(n+1)^2+1)/3 := by
  have h1 := h.first_shell_row n
  have h2 := h.second_shell_row n hn
  have h3 := h.third_shell_row n hn
  have he := edge_difference n hn
  have hm := marked_arithmetic n hn
  unfold shellCount
  omega

end QuadRecurrence
end OMA.A198014Work
