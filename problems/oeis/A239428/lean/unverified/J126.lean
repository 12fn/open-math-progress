import J125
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

open Nat (primeCounting)

theorem no_gain (h : ¬p.Prime) (hl : p ≤ q+1) : primeCounting p ≤ primeCounting q := by
  rcases le_or_gt p q with hp|hp
  · exact Nat.monotone_primeCounting hp
  rw [show p = q+1 by omega] at h ⊢
  unfold primeCounting Nat.primeCounting'
  rw [Nat.count_succ,if_neg h,add_zero]

theorem flat (hk : 0 < k) (h : ¬ (intervalCount k).Prime)
    (h' : ¬ (intervalCount (k+1)).Prime) :
    primeCounting (intervalCount k) = primeCounting (intervalCount (k+1)) := by
  have hl : intervalCount k ≤ intervalCount (k+1)+1 := by
    have hs := step_eq k hk
    split_ifs at hs <;> omega
  exact le_antisymm (no_gain h hl) (no_gain h' (A239428.step k))

def gap (n x H : ℕ) : Prop := ∀ i ≤ H, ¬ (intervalCount (n-(x+i))).Prime

theorem flat_gap (hx : x+H < n) (hg : gap n x H) :
    ∀ i ≤ H, primeCounting (intervalCount (n-(x+i))) = primeCounting (intervalCount (n-x)) := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hh : n-(x+(i+1))+1 = n-(x+i) := by omega
    have hf := flat (by omega : 0 < n-(x+(i+1))) (hg (i+1) hi) (by rw [hh];exact hg i (by omega))
    rw [hh] at hf
    exact hf.trans (ih (by omega))

end
end A239428.Local
