import J101
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

def kept (f : ℕ → ℕ) (N H Y k : ℕ) := (cells N H 0).filter fun j =>
  f j ∈ short N (k^3) ∧ f j ∉ waste N H Y k

def tall (f : ℕ → ℕ) (N H k : ℕ) :=
  (cells N H 0).filter fun j => f j ∈ long N (k^3)

def piece (f : ℕ → ℕ) (N H J k q : ℕ) :=
  (kept f N H (J*H) k).filter fun j => (j-1)/J=q

def mono (f : ℕ → ℕ) (N H J k q : ℕ) (i : ℕ × Bool) :=
  (piece f N H J k q).filter fun j => f j ∈ layer N i

variable {f : ℕ → ℕ}

theorem split_grid (hf : Select f H N) (Y k : ℕ) :
    (cells N H 0).card ≤
      (tall f N H k).card+(waste N H Y k).card+(kept f N H Y k).card := by
  let W := (cells N H 0).filter fun j => f j ∈ waste N H Y k
  have hw : W.card ≤ (waste N H Y k).card :=
    card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2)
      (fun _ hx _ hy => hf.inj (mem_filter.mp hx).1 (mem_filter.mp hy).1)
  have hs : cells N H 0 ⊆ (tall f N H k ∪ W) ∪ kept f N H Y k := by
    intro j hj
    by_cases h : f j ∈ short N (k^3)
    · by_cases h' : f j ∈ waste N H Y k
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,h'⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hj,h,h'⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨hj,mem_sdiff.mpr ⟨(hf _ hj).1,h⟩⟩))
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_left hw _)) _))

theorem piece_sub : piece f N H J k q ⊆ batch N H J q := by
  intro j h
  obtain ⟨hj,hq⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,hq⟩

theorem piece_sum (hf : Select f H N) (hn : 0 < N) (hj : 0 < J) (hh : 0 < H) (k : ℕ) :
    (kept f N H (J*H) k).card = ∑ q ∈ groups N (J*H), (piece f N H J k q).card := by
  have hm : Set.MapsTo (fun j => (j-1)/J) ↑(kept f N H (J*H) k) ↑(groups N (J*H)) := by
    intro j hj'
    have ht : j ∈ piece f N H J k ((j-1)/J) := mem_filter.mpr ⟨hj',rfl⟩
    have he := location hf hj (piece_sub ht)
    obtain ⟨ha,hb,_⟩ := enter_info hn (hf _ (mem_filter.mp hj').1).1
    exact (group_spec (by positivity : 0 < J*H)).mpr (by dsimp;omega)
  exact card_eq_sum_card_fiberwise hm

theorem pieces (f : ℕ → ℕ) (N H J k q : ℕ) :
    (piece f N H J k q).card ≤ ∑ i ∈ colors k, (mono f N H J k q i).card := by
  apply le_trans _ (card_biUnion_le (s:=colors k) (t:=mono f N H J k q))
  apply card_le_card
  intro j hj
  have he := (mem_filter.mp (mem_filter.mp hj).1).2.1
  simp only [short,mem_filter] at he
  obtain ⟨he,x,hx,b,hb⟩ := he
  exact mem_biUnion.mpr ⟨(x,b),mem_product.mpr ⟨hx,mem_univ _⟩,
    mem_filter.mpr ⟨hj,mem_filter.mpr ⟨he,hb⟩⟩⟩

end
end A239428.Thin
