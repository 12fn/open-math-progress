import D114
namespace A239428.Frequent
open OMA.S_oeis_a239428 Finset Batch Explicit
open Triple (order)
open scoped Classical
variable {n m u v G : ℕ}

theorem density (hn : 0 < n) (h : Enough n u v) :
    n ≤ 102*(order n+2)^2*(high n).card := by
  let T := Ioc (n/4) n
  let B := T \ high n
  let s := (group u).card
  let r := (group v).card
  let c := fun t => (cell u v t).card
  have h₁ : ∑ t ∈ high n, c t ≤ (high n).card*r := by
    simpa using sum_le_sum (s:=high n) (fun t _ => cell_bound u v t)
  have h₂ : 2*n*(∑ t ∈ B, c t) ≤ n*(s*r) := by
    have he (t) (ht : t ∈ B) : 2*n*c t ≤ s*r :=
      loss h (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2
    have hh : B.card ≤ n := (card_le_card (show B ⊆ T from sdiff_subset)).trans
      (by simp [T])
    rw [mul_sum]
    exact (sum_le_sum he).trans (by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ hh)
  have he : (∑ t ∈ B, c t)+(∑ t ∈ high n, c t)=s*r :=
    (sum_sdiff (show high n ⊆ T from filter_subset ..)).trans (cell_total h.total).symm
  have hp : 0 < r := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by omega) h.product)
  have hs : s ≤ 2*(high n).card := by
    apply le_of_mul_le_mul_right _ hp
    have ht : 2*(∑ t ∈ B, c t) ≤ s*r := le_of_mul_le_mul_left (by
      linarith only [h₂]) hn
    linarith only [ht,h₁,he]
  exact h.first.trans ((Nat.mul_le_mul_left _ hs).trans_eq (by ring))

theorem density_large (hn : 2^25 ≤ n) :
    n ≤ 102*(order n+2)^2*(high n).card := by
  rcases lt_or_ge n (2^36) with h|h
  · exact density (by omega) (intermediate hn h)
  · exact density (by omega) (balanced h)

end A239428.Frequent
