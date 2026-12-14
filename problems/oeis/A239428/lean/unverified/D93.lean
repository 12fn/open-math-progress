import D92
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


def area (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => area r k + (r (k+1)-r k)*r (8-(k+1))

def Region (b k : ℕ) (r : ℕ → ℕ) :=
  ∃ H ⊆ good 0 (k*b), H.card = r k ∧
    ∃ D : Finset (ℕ × ℕ), area r k ≤ D.card ∧
      ∀ z ∈ D, z.1 ∈ H ∧ (intervalCount z.2).Prime ∧ z.1+z.2 ≤ 8*b

theorem rectangles {r : ℕ → ℕ} {b k : ℕ} (hz : r 0 = 0)
    (hs : ∀ j < 7, r j ≤ r (j+1))
    (hr : ∀ j ≤ 7, r j ≤ (good 0 (j*b)).card) (hk : k ≤ 7) : Region b k r := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,hz.symm,∅,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨H,hH,hc,D,hl,hd⟩ := ih (by omega)
    have he : H ⊆ good 0 ((k+1)*b) :=
      hH.trans (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.mul_le_mul_right b (by omega))))
    have hh : r (k+1)-r k ≤ (good 0 ((k+1)*b) \ H).card := by
      rw [card_sdiff_of_subset he,hc]
      exact Nat.sub_le_sub_right (hr _ hk) _
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hh
    have hu : Disjoint H T := by
      rw [disjoint_left]
      exact fun _ hx hy => (mem_sdiff.mp (hT hy)).2 hx
    let Y := good 0 ((8-(k+1))*b)
    have hv : Disjoint D (T ×ˢ Y) := by
      rw [disjoint_left]
      exact fun z hx hy => disjoint_left.mp hu (hd z hx).1 (mem_product.mp hy).1
    refine ⟨H ∪ T,union_subset he (hT.trans sdiff_subset),?_,D ∪ T ×ˢ Y,?_,?_⟩
    · rw [card_union_of_disjoint hu,hc,ht]
      have := hs k (by omega)
      omega
    · rw [card_union_of_disjoint hv,card_product,ht,area]
      exact Nat.add_le_add hl (Nat.mul_le_mul_left _ (hr _ (by omega)))
    · intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact ⟨mem_union_left _ (hd z hz).1,(hd z hz).2⟩
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      have h₁ := (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp (hT hx)).1).1).2
      have h₂ := (mem_Ioc.mp (mem_filter.mp hy).1).2
      refine ⟨mem_union_right _ hx,(mem_filter.mp hy).2,(Nat.add_le_add h₁ h₂).trans ?_⟩
      rw [← add_mul,Nat.add_sub_of_le (by omega : k+1 ≤ 8)]

end

end A239428.Explicit
