import J122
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

theorem alternatives :
    ∃ C : ℕ, 10 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ n j H M : ℕ, 2*N+53 ≤ n →
      0 < H → rest j n ≤ H → limit C H ≤ depth (order N) →
      2^49 * (M:ℝ) * H^2 * log (depth (order N))^4 ≤ N →
      defect n ≤ j*Spread.cost+1 ∨
      factor 8^2 * (N:ℝ) ≤ penalty C H * (high N M).card := by
  obtain ⟨C,hC⟩ := exists_valid
  refine ⟨C,hC.1,?_⟩
  filter_upwards [enough,Triple.order_tends.eventually (eventually_ge_atTop 1600),
    eventually_gt_atTop 0] with N he hk hn
  intro n j H M hx hp hh hy hm
  rcases le_or_gt (defect n) (j*Spread.cost+1) with h|h
  · exact Or.inl h
  exact Or.inr (apply_density hC hp hk hy he (short_all hn hx hh h) hm)

theorem nearby (h : Valid C) (hp : 0 < H) (hk : 1600 ≤ order N)
    (hy : limit C H ≤ depth (order N)) (he : N ≤ 8*(order N)^2*(enters N).card)
    (hm : 2^49 * (M:ℝ) * H^2 * log (depth (order N))^4 ≤ N)
    (hf : penalty C H * (high N M).card < factor 8^2 * (N:ℝ)) :
    ∃ x ∈ enters N, ∀ i ≤ H, (intervalCount (x+i)).Prime := by
  have hn : 0 < N := by have : order N ≤ N := Nat.log_le_self _ _;omega
  have hu : ¬ enters N ⊆ short N H := fun hs => hf.not_ge (apply_density h hp hk hy he hs hm)
  obtain ⟨x,hx,hv⟩ := not_subset.mp hu
  refine ⟨x,hx,fun i hi => ?_⟩
  rw [stays hn (mem_sdiff.mpr ⟨hx,hv⟩) i hi]
  exact (enter_info hn hx).2.2.1

end
end A239428.Local
