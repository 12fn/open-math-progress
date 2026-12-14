import Local19
namespace A239428.Sift
open Nat hiding log
open Finset A239428.Edge A239428.Residues
open Real (log)

theorem event_choice {x : ℕ} (h : event x) : gateAt 0 false x ∨ gateAt 0 true x := by
  simp only [gateAt, Bool.false_eq_true, ↓reduceIte, add_zero]
  have := h.2.1
  tauto

theorem split_pairs (Y n : ℕ) :
    (like n).card + 2 * (mixed n).card ≤
      2*(Y+1) + (pairs Y (n+2) false false).card + (pairs Y (n+2) false true).card +
        (pairs Y (n+2) true false).card + (pairs Y (n+2) true true).card := by
  rw [← aligned_eq,← opposed_card]
  have hd : Disjoint (aligned n) (opposed n) := by
    rw [disjoint_left]
    exact fun _ h h' => (mem_filter.mp h').2.2.2 (mem_filter.mp h).2.2.2
  rw [← card_union_of_disjoint hd]
  let L := range (Y+1)
  let R := L.image (fun y => n+2-y)
  let A := pairs Y (n+2)
  have hs : aligned n ∪ opposed n ⊆
      L ∪ R ∪ A false false ∪ A false true ∪ A true false ∪ A true true := by
    intro x hx
    have hh : x ∈ range (n+3) ∧ event x ∧ event (n+2-x) := by
      rcases mem_union.mp hx with h|h <;> obtain ⟨h,h₁,h₂,_⟩ := mem_filter.mp h <;>
        exact ⟨h,h₁,h₂⟩
    obtain ⟨hr,h₁,h₂⟩ := hh
    have ht := mem_range.mp hr
    simp only [mem_union]
    by_cases hl : x ≤ Y
    · have : x ∈ L := mem_range.mpr (by omega)
      tauto
    by_cases hu : n+2-x ≤ Y
    · have : x ∈ R := mem_image.mpr ⟨n+2-x,mem_range.mpr (by omega),by omega⟩
      tauto
    have ha (b c : Bool) (hb : gateAt 0 b x) (hc : gateAt 0 c (n+2-x)) :
        x ∈ A b c := mem_filter.mpr ⟨hr,by omega,by omega,hb,hc⟩
    rcases event_choice h₁ with h|h <;> rcases event_choice h₂ with g|g <;>
      have := ha _ _ h g <;> tauto
  have hl : L.card = Y+1 := card_range _
  have hr : R.card ≤ L.card := card_image_le
  have ht := card_le_card hs
  have hh := card_union_le L R
  have h₁ := card_union_le (L ∪ R) (A false false)
  have h₂ := card_union_le (L ∪ R ∪ A false false) (A false true)
  have h₃ := card_union_le (L ∪ R ∪ A false false ∪ A false true) (A true false)
  have h₄ := card_union_le (L ∪ R ∪ A false false ∪ A false true ∪ A true false) (A true true)
  unfold A at *
  omega

theorem pointwise_edges {K Y n : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ n+3) :
    ((like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)) *
      (dropFactor K Y (pairPrimes K Y (n+2)) * (factor K * log Y ^ 2)) ≤ 16*(n+3) := by
  have hd : 0 < dropFactor K Y (pairPrimes K Y (n+2)) :=
    prod_pos fun p h => euler_pos (prime_info.mp (mem_sdiff.mp h).1).1
  have hf := factor_pos K
  have hh := Nat.cast_le (α := ℝ) |>.mpr (split_pairs Y n)
  have hb := pair_bound (t := n+2) hk hy ht
  have hu := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ dropFactor K Y (pairPrimes K Y (n+2)) * (factor K * log Y ^ 2) by positivity)
  push_cast at hu hb
  linarith only [hu,hb false false,hb false true,hb true false,hb true true]
end A239428.Sift
