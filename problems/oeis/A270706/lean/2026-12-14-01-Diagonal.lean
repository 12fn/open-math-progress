import ColShort
namespace A270706.Pocket
open Finset Real Filter Smooth Average Curve
open scoped Topology
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma strictG : StrictMono (fun x : ℕ => G (1+x)) := by
  intro x y h
  have hh := shift_strict (n := 0) (Nat.add_lt_add_left h 1)
  rw [shift,shift] at hh
  change G (1+x) < G (1+y)
  unfold G
  zify
  push_cast at hh
  linarith

lemma column_last {X j d : ℕ} (hX : 128 ≤ X) (hj : j ≤ X)
    (s : Finset ℕ) (hs : s ⊆ Icc (X^5+1) d) {x : ℕ} (hx : x ∈ range j) :
    ∑ q ∈ s, ∑ y ∈ range j, collision q x y ≤ 1+log d := by
  apply le_trans _ (sum_recip (hs.trans (Icc_subset_Icc (by omega) le_rfl)))
  apply sum_le_sum
  intro q hq
  have hg : G (X+1) < q := by
    apply (Fine.G_le (by omega : 1 ≤ X)).trans_lt
    apply lt_of_le_of_lt _ (show X^5 < q from (mem_Icc.mp (hs hq)).1)
    rw [pow_succ' X 4]
    gcongr
  have h (y : ℕ) (hy : y ∈ range j) : G (1+y) < q := by
    have := mem_range.mp hy
    exact (G_mono (by omega : 1+y ≤ X+1)).trans_lt hg
  rw [sum_eq_single_of_mem x hx]
  · simp [collision,Nat.ModEq.refl]
  intro y hy hn
  apply if_neg
  intro he
  apply hn
  apply strictG.injective
  change G (1+y) = G (1+x)
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt (h y hy),Nat.mod_eq_of_lt (h x hx)] using he

lemma column_total {X B j d : ℕ} (hb : 2 ≤ B) (hB : Slow B) (hX : Flat X)
    (hl : B^2 ≤ X) (hx : 128 ≤ X) (hj : j ≤ X)
    (s : Finset ℕ) (hs : s ⊆ Icc (B+1) d) (ho : ∀ q ∈ s, ¬2 ∣ q)
    {x : ℕ} (hi : x ∈ range j) :
    ∑ q ∈ s, ∑ y ∈ range j, collision q x y ≤
      1+log d + X*((1+12*penalty B)/B) := by
  rw [←sum_filter_add_sum_filter_not s (fun q => q ≤ X^5),add_comm]
  apply add_le_add
  · apply column_last hx hj _ _ hi
    intro q hq
    obtain ⟨h,e⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨by omega,(mem_Icc.mp (hs h)).2⟩
  apply col_short hb hB hX hl hj
  · intro q hq
    obtain ⟨h,e⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hs h)).1,e⟩
  · exact fun q hq => ho q (mem_filter.mp hq).1

end
end A270706.Pocket
