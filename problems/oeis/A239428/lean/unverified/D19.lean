import D18
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


noncomputable def tax (q : ℕ) := ∑ p ∈ q.primeFactors, 2/(p:ℝ)

theorem buckets_total (A : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ r ∈ range p, (bucket A p r).card = A.card :=
  (card_eq_sum_card_fiberwise (f := fun x => x%p) (s := A) (t := range p)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp))).symm

theorem cheapest {f : ℕ → ℕ} {p : ℕ} (hp : 2 ≤ p) :
    ∃ a < p, ∃ b < p, a ≠ b ∧ p*(f a+f b) ≤ 2*∑ i ∈ range p, f i := by
  obtain ⟨a,ha,hle⟩ := exists_min_image (range p) f (by simp;omega)
  have he : ((range p).erase a).card = p-1 := by rw [card_erase_of_mem ha,card_range]
  obtain ⟨b,hb,hmin⟩ := exists_min_image ((range p).erase a) f
    (card_pos.mp (by rw [he];omega))
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  refine ⟨a,mem_range.mp ha,b,mem_range.mp hb,hne.symm,?_⟩
  have hl := sum_le_sum hmin
  rw [sum_const,smul_eq_mul,he] at hl
  rw [← add_sum_erase _ _ ha]
  have hv := Nat.mul_le_mul_left (p-2) (hle b hb)
  have h₀ := Nat.sub_add_cancel (by omega : 2 ≤ p)
  have h₁ : p-1=p-2+1 := by omega
  rw [h₁] at hl
  conv_lhs => lhs; rw [← h₀]
  linarith only [hl,hv]

theorem remove_two (A : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ∃ B ⊆ A, (support B p).card+2 ≤ p ∧
      (A.card:ℝ) ≤ B.card+2/(p:ℝ)*A.card := by
  obtain ⟨a,ha,b,hb,hab,ht⟩ := cheapest (f := fun r => (bucket A p r).card) hp.two_le
  rw [buckets_total A hp.pos] at ht
  let B := A \ (bucket A p a ∪ bucket A p b)
  have hl : A ⊆ B ∪ (bucket A p a ∪ bucket A p b) := by
    intro x hx
    by_cases h : x ∈ bucket A p a ∪ bucket A p b
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  refine ⟨B,sdiff_subset, support_two ha hb hab ?_,?_⟩
  · intro x hx
    obtain ⟨hx,h⟩ := mem_sdiff.mp hx
    exact ⟨fun he => h (mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)),
      fun he => h (mem_union_right _ (mem_filter.mpr ⟨hx,he⟩))⟩
  have hs := (card_le_card hl).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  rw [div_mul_eq_mul_div]
  refine le_trans (by exact_mod_cast hs : (A.card:ℝ) ≤ B.card +
    (((bucket A p a).card:ℝ)+(bucket A p b).card)) (add_le_add le_rfl ?_)
  rw [le_div_iff₀ (by exact_mod_cast hp.pos : 0 < (p:ℝ)),mul_comm]
  exact_mod_cast ht

end A239428.Classes
