import D30
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

theorem half_clean (s : Block A N K L Y k q c R) {a : ℕ} (ha : a ∈ fat A k q) (x : ℕ) :
    (bucket A q a).card ≤ 2 * ((bucket A q a).filter (fun y => loss R L Y (x+y) ≤ 1/2)).card := by
  let B := bucket A q a
  have ht : ((B.card:ℝ)-(B.filter (fun y => loss R L Y (x+y) ≤ 1/2)).card) ≤
      4*∑ y ∈ B, cost R q L Y (x+y) := by
    rw [← sum_boole,← show (∑ _x ∈ B, (1:ℝ)) = B.card by simp,← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro y _
    have := cost_nonneg R q L Y (x+y)
    have := cost_cover R q L Y (x+y)
    split <;> linarith [s.he]
  have hh := few_excess s ha x
  unfold B at ht
  exact_mod_cast (show ((bucket A q a).card:ℝ) ≤
    2*((bucket A q a).filter (fun y => loss R L Y (x+y) ≤ 1/2)).card by linarith)

def compatible (A : Finset ℕ) (k q r : ℕ) :=
  (fat A k q).filter fun a => back q r a ∈ fat A k q

theorem matched {r : ℕ} (hr : r < q) (hm : 3*q < 4*(fat A k q).card) :
    q ≤ 2*(compatible A k q r).card := by
  let F := fat A k q
  let D := F.filter (fun a => back q r a ∉ F)
  have hs : F ⊆ range q := filter_subset ..
  have he : D.card ≤ (range q \ F).card := by
    apply card_le_card_of_injOn (back q r)
    · intro a ha
      exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),(mem_filter.mp ha).2⟩
    · intro x hx y hy he
      have hx' := mem_range.mp (hs (mem_filter.mp hx).1)
      have hy' := mem_range.mp (hs (mem_filter.mp hy).1)
      have h : x+back q r x ≡ y+back q r x [MOD q] := by
        unfold Nat.ModEq
        rw [back_add hr hx',he,back_add hr hy']
      have ht := Nat.ModEq.add_right_cancel' _ h
      unfold Nat.ModEq at ht
      rwa [Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] at ht
  have ht : (compatible A k q r).card + D.card = F.card :=
    card_filter_add_card_filter_not ..
  have hu := card_sdiff_add_card_eq_card hs
  rw [card_range] at hu
  change 3*q < 4*F.card at hm
  omega

end A239428.Classes
