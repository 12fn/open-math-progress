import J128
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

def oscillation (n x H : ℕ) := (range (H+1)).sup fun i =>
  (range (H+1)).sup fun j => level n x i - level n x j

theorem osc_le (hx : x+H < n) : oscillation n x H ≤ weight n x H := by
  unfold oscillation
  apply Finset.sup_le
  intro i hi
  apply Finset.sup_le
  intro j hj
  exact Nat.sub_le_iff_le_add'.mpr (back_le hx (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj)))

theorem osc_bound {i : ℕ} (hi : i ≤ H) (hj : j ≤ H) :
    level n x i - level n x j ≤ oscillation n x H := by
  unfold oscillation
  exact le_trans (le_sup (f := fun j => level n x i - level n x j)
    (mem_range.mpr (Nat.lt_succ_of_le hj))) (le_sup (f := fun i =>
      (range (H+1)).sup fun j => level n x i - level n x j)
      (mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem variation (hn : 0 < N) (hx : 4*N+2*H ≤ n) :
    ∑ x ∈ long N H, oscillation n x H ≤ a n := by
  refine le_trans (sum_le_sum ?_) (reflected_mass hn hx)
  intro x h
  have := (enter_info hn (mem_sdiff.mp h).1).2.1
  exact osc_le (by omega)

def dry (n N H : ℕ) := (long N H).filter fun x => gap n x H

theorem dry_large (hn : 0 < N) (hx : 4*N+2*H ≤ n) :
    (long N H).card ≤ (dry n N H).card + a n := by
  let A := long N H
  let B := dry n N H
  have h : (A \ B).card ≤ a n := by
    have he : (A \ B).card = ∑ _ ∈ A \ B, 1 := by simp
    rw [he]
    refine le_trans (sum_le_sum (g := fun x => weight n x H) ?_) <|
      le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _))
      (reflected_mass hn hx)
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    exact Nat.pos_of_ne_zero (fun he => hb (mem_filter.mpr ⟨ha,zero_iff.mp he⟩))
  have := le_card_sdiff B A
  change A.card ≤ B.card + a n
  omega

end
end A239428.Local
