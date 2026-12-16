import J80
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem count_total (hn : 0 < N) (hx : N ≤ X)
    (hx' : X ≤ N+Y/4) (hy : Y ≤ N) (hh : H ≤ Y) (hp : 0 < H) (M : ℕ) :
    (cells N H 0).card*(good (Y/4) Y).card*H ≤
      (goodTotals X M).card*(3*Y) + 2*X*(M*H) := by
  obtain ⟨f,hf⟩ := selection H N
  have he : 2*X = (Ioc X (3*X)).card := by rw [Nat.card_Ioc];omega
  rw [hf.total hn hx hx' hy,sum_mul,he,← smul_eq_mul (Ioc X (3*X)).card,← sum_const,
    ← smul_eq_mul (goodTotals X M).card,← sum_const,goodTotals,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  split
  · exact (hf.bound hp hh t).trans (Nat.le_add_right ..)
  · rename_i ht
    rw [zero_add]
    exact Nat.mul_le_mul_right _ ((hf.one hn hy t).trans (le_of_not_ge ht))

theorem lower_total (hc : X ≤ 2^124*(H*(cells N H 0).card)) (hy : 2^23 ≤ Y) :
    X*Y ≤ 2^129*(order Y+2)^2*((cells N H 0).card*(good (Y/4) Y).card*H) := by
  calc
    _ ≤ _ := Nat.mul_le_mul hc (Explicit.quarter hy)
    _ = (2^124*25)*(order Y+2)^2*((cells N H 0).card*(good (Y/4) Y).card*H) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem high_count (hn : 0 < N) (hx : N ≤ X)
    (hx' : X ≤ N+Y/4) (hy : Y ≤ N) (hh : H ≤ Y) (hp : 0 < H)
    (hc : X ≤ 2^124*(H*(cells N H 0).card)) (hl : 2^23 ≤ Y)
    (hu : 2^132*(order Y+2)^2*M*H ≤ Y) :
    X ≤ 2^132*(order Y+2)^2*(goodTotals X M).card := by
  have h₁ := (lower_total hc hl).trans (Nat.mul_le_mul_left _
    (count_total hn hx hx' hy hh hp M))
  apply le_of_mul_le_mul_right _ (show 0 < Y by omega)
  linarith only [h₁,Nat.mul_le_mul_left X hu,Nat.zero_le (X*Y)]

end
end A239428.Partial
