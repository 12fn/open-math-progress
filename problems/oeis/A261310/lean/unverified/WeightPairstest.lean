import PowerSized
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {k m M A : ℕ}

def overlapWeight (S : Finset ℕ) (f : ℕ → ℕ) :=
    ∑ i ∈ S, ∑ j ∈ S.erase i, min (f i) (f j)

theorem remove_heaviest {f : ℕ → ℕ} (hi : i ∈ S) (hx : ∀ j ∈ S, f j ≤ f i) :
    overlapWeight S f = overlapWeight (S.erase i) f + 2*∑ j ∈ S.erase i, f j := by
  unfold overlapWeight
  rw [←sum_erase_add S _ hi]
  have h1 : (∑ j ∈ S.erase i, min (f i) (f j)) = ∑ j ∈ S.erase i, f j :=
    sum_congr rfl fun j hj => min_eq_right (hx j (mem_erase.mp hj).2)
  rw [h1,two_mul,←add_assoc,←sum_add_distrib]
  apply congrArg (· + ∑ j ∈ S.erase i, f j)
  apply sum_congr rfl
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  rw [←sum_erase_add (S.erase j) _ (mem_erase.mpr ⟨Ne.symm hne,hi⟩),erase_right_comm,
    min_eq_left (hx j hj)]

theorem overlap_cost (k : ℕ) (f : ℕ → ℕ) (hm : ∀ i ∈ S, f i ≤ A) :
    2*k*(∑ i ∈ S, f i) ≤ k*(k+1)*A + overlapWeight S f := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi,hx⟩ := exists_max_image S f hs
      have h1 := ih (S:=S.erase i) (fun j hj => hm j (mem_erase.mp hj).2)
      have h2 := Nat.mul_le_mul_left (2*(k+1)) (hm i hi)
      rw [←sum_erase_add S f hi,remove_heaviest hi hx]
      linarith only [h1,h2]
    simp [not_nonempty_iff_eq_empty.mp hs]

end ZeroSpacing
#check Finset.exists_subset_cardinality_eq
