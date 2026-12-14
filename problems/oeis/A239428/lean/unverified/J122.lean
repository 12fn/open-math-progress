import J121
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

def penalty (C H : ℕ) : ℝ :=
  2^60*(H:ℝ)^2*(1+10*log (limit C H))^4

theorem remove_coeff (h : Valid C) (hp : 0 < H) :
    factor 8^2 ≤ penalty C H*(coeff H^2*factor (limit C H)^2/96) := by
  let L := limit C H
  have hl : 8 ≤ L := le_trans (by omega) (limit_large h hp)
  have hf := pow_le_pow_left₀ (factor_pos 8).le (factor_lower hl) 2
  apply le_trans hf
  unfold penalty coeff
  change (16*(1+10*log (L:ℝ))^2*factor L)^2 ≤
    2^60*(H:ℝ)^2*(1+10*log L)^4*((1/(2^22*(H:ℝ)))^2*factor L^2/96)
  field_simp
  have ht := sq_nonneg (factor L)
  linarith only [ht]

theorem apply_density (h : Valid C) (hp : 0 < H) (hk : 1600 ≤ order N)
    (hy : limit C H ≤ depth (order N)) (he : N ≤ 8*(order N)^2*(enters N).card)
    (hs : enters N ⊆ short N H)
    (hm : 2^49 * (M:ℝ) * H^2 * log (depth (order N))^4 ≤ N) :
    factor 8^2 * (N:ℝ) ≤ penalty C H * (high N M).card := by
  have hn : 0 < N := by have : order N ≤ N := Nat.log_le_self _ _;omega
  have hl := limit_large h hp
  obtain ⟨A,ha,hb,hc⟩ := uniform_gate hs hp hk (hl.trans hy) he
  have ht : 32*(M:ℝ)*log (depth (order N))^4 ≤ coeff H^2*N := by
    unfold coeff
    field_simp
    linarith only [hm]
  have hd := Sift.density (by omega) hl hy (Triple.depth_pow hn) ha hb hc (coeff_pos hp)
    (sufficient h hp) ht
  refine (mul_le_mul_of_nonneg_right (remove_coeff h hp) (Nat.cast_nonneg N)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (by unfold penalty; positivity)

end
end A239428.Local
