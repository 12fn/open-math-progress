import J58
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def off (X w : ℕ) : Finset Quad :=
  (range w).biUnion fun i =>
    (shifts X (i+1) ×ˢ range w).image fun z => ((z.1,z.1+(i+1)),(z.2+(i+1),z.2))

def rev (z : Quad) : Quad := (z.1.swap,z.2.swap)

theorem off_card (X w : ℕ) :
    (off X w).card ≤ (∑ i ∈ range w, (shifts X (i+1)).card)*w := by
  unfold off
  apply card_biUnion_le.trans
  rw [sum_mul]
  exact sum_le_sum fun _ _ => card_image_le.trans (by rw [card_product,card_range])

theorem in_off {a b c d : ℕ} (ha : a ∈ X.primesLE) (hb : b ∈ X.primesLE)
    (hc : c ∈ range w) (hd : d ∈ range w) (he : a+c=b+d) (hh : a < b) :
    ((a,b),(c,d)) ∈ off X w := by
  have ht := mem_range.mp hc
  refine mem_biUnion.mpr ⟨b-a-1,mem_range.mpr (by omega),?_⟩
  refine mem_image.mpr ⟨(a,d),mem_product.mpr ⟨mem_filter.mpr ⟨ha,?_⟩,hd⟩,?_⟩
  · change (a+(b-a-1+1)).Prime
    rw [show a+(b-a-1+1)=b by omega]
    exact (mem_primesLE.mp hb).2
  · simp only [Prod.mk.injEq,true_and,and_true]
    omega

theorem energy (hs : A ⊆ X.primesLE) (w : ℕ) :
    A.addEnergy (range w) ≤
      (primeCounting X+2*∑ j ∈ range w, (shifts X (j+1)).card)*w := by
  let B := (X.primesLE ×ˢ range w).image fun z => ((z.1,z.1),(z.2,z.2))
  unfold Finset.addEnergy
  apply le_trans (b:=(B ∪ (off X w ∪ (off X w).image rev)).card)
  · apply card_le_card
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ht
    simp only [mem_filter,mem_product] at ht
    obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩ := ht
    rcases lt_trichotomy a b with h|rfl|h
    · exact mem_union_right _ (mem_union_left _ (in_off (hs ha) (hs hb) hc hd he h))
    · have : c=d := by omega
      subst d
      exact mem_union_left _ (mem_image.mpr ⟨(a,c),mem_product.mpr ⟨hs ha,hc⟩,rfl⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨((b,a),(d,c)),in_off (hs hb) (hs ha) hd hc he.symm h,rfl⟩))
  · rw [add_mul,mul_assoc,two_mul]
    refine (card_union_le ..).trans (Nat.add_le_add ?_ ((card_union_le ..).trans
      (Nat.add_le_add (off_card X w) (card_image_le.trans (off_card X w)))))
    exact card_image_le.trans (by rw [card_product,card_range,primesLE_card_eq_primeCounting])

end
end A239428.Spread
