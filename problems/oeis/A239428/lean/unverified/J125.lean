import J124
namespace A239428.Local
open OMA.S_oeis_a239428 Finset Frequency Filter
open Triple (order)
open A239428.Basis (defect)
open Sift hiding cost
open Cyclic (Pack)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

open Triple (depth)

theorem dense_short (h : Valid C) (hp : 0 < H) (hk : 1600 ≤ order N)
    (hy : limit C H ≤ depth (order N))
    (hs : N ≤ 16*(order N)^2*(short N H).card)
    (hm : 2^49 * (M:ℝ) * H^2 * log (depth (order N))^4 ≤ N) :
    factor 8^2 * (N:ℝ) ≤ penalty C H * (high N M).card := by
  have hn : 0 < N := by have : order N ≤ N := Nat.log_le_self _ _;omega
  have hl := limit_large h hp
  obtain ⟨A,ha,hb,hc⟩ := short_gate hp hk hs
  have ht : 32*(M:ℝ)*log (depth (order N))^4 ≤ coeff H^2*N := by
    unfold coeff
    field_simp
    linarith only [hm]
  have hd := Sift.density (by omega) hl hy (Triple.depth_pow hn) ha hb hc (coeff_pos hp)
    (sufficient h hp) ht
  refine (mul_le_mul_of_nonneg_right (remove_coeff h hp) (Nat.cast_nonneg N)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (by unfold penalty; positivity)

theorem many_long (he : N ≤ 8*(order N)^2*(enters N).card)
    (ht : ¬N ≤ 16*(order N)^2*(short N H).card) :
    N ≤ 16*(order N)^2*(long N H).card := by
  have eq : (long N H).card+(short N H).card = (enters N).card :=
    card_sdiff_add_card_eq_card (by intro x hx; simp only [short,mem_filter] at hx;exact hx.1)
  rw [← eq] at he
  linarith only [he,not_le.mp ht]

end
end A239428.Local
