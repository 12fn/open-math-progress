import J129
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

theorem dry_info (hn : 0 < N) (hx : 4*N+2*H ≤ n) (he : x ∈ dry n N H) :
    N < x ∧ x ≤ 2*N ∧ (2*x-1).Prime ∧
    (∀ i ≤ H, (intervalCount (x+i)).Prime ∧ ¬ (back n x i).Prime ∧
      level n x i = level n x 0) ∧
    ∀ y ∈ dry n N H, x < y → x+H < y := by
  obtain ⟨ha,hg⟩ := mem_filter.mp he
  obtain ⟨hl,hu,hp,hs⟩ := enter_info hn (mem_sdiff.mp ha).1
  refine ⟨hl,hu,hs,fun i hi => ⟨by rwa [stays hn ha i hi],hg i hi,?_⟩,?_⟩
  · exact flat_gap (by omega) hg i hi
  intro y hy h
  exact apart hn ha (mem_filter.mp hy).1 h

def Pressure (n : ℕ) : Prop :=
  ∀ N H : ℕ, 0 < N → 4*N+2*H ≤ n →
  (∑ x ∈ long N H, oscillation n x H ≤ 1) ∧
  ∀ C M : ℕ, Valid C → 0 < H → 1600 ≤ order N → limit C H ≤ depth (order N) →
    N ≤ 8*(order N)^2*(enters N).card →
    2^49 * (M:ℝ) * H^2 * log (depth (order N))^4 ≤ N →
    factor 8^2 * (N:ℝ) ≤ penalty C H * (high N M).card ∨
    N ≤ 16*(order N)^2*((dry n N H).card+1)

theorem pressure (ha : a n ≤ 1) : Pressure n := by
  intro N H hn hx
  refine ⟨(variation hn hx).trans ha,?_⟩
  intro C M hC hp hk hy he hm
  by_cases hs : N ≤ 16*(order N)^2*(short N H).card
  · exact Or.inl (dense_short hC hp hk hy hs hm)
  exact Or.inr ((many_long he hs).trans (Nat.mul_le_mul_left _
    ((dry_large hn hx).trans (Nat.add_le_add_left ha _))))

end
end A239428.Local
