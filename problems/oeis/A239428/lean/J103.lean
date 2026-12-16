import J102
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

def translated (f : ℕ → ℕ) (N H J k q : ℕ) (i : ℕ × Bool) :=
  (mono f N H J k q i).image (fun j => f j-q*(J*H))

variable {f : ℕ → ℕ} {i : ℕ × Bool}

theorem mono_sub : mono f N H J k q i ⊆ batch N H J q :=
  (filter_subset ..).trans piece_sub

theorem translated_sub : translated f N H J k q i ⊆ values f N H J q :=
  image_mono _ mono_sub

theorem translated_card (hf : Select f H N) (hj : 0 < J) :
    (translated f N H J k q i).card = (mono f N H J k q i).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have ha := location hf hj (mono_sub hx)
  have hb := location hf hj (mono_sub hy)
  dsimp at he
  exact hf.inj (mem_filter.mp (mono_sub hx)).1 (mem_filter.mp (mono_sub hy)).1 (by omega)

theorem translated_info (hf : Select f H N) (hj : 0 < J) (hi : i ∈ colors k)
    (hx : x ∈ translated f N H J k q i) :
    q*(J*H)+x ∈ layer N i ∧
    (neighbors (layer N i) (blocked (J*H)) (q*(J*H)+x)).card ≤ allowance H k := by
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hx
  rw [Nat.add_sub_of_le (location hf hj (mono_sub hj')).1.le]
  obtain ⟨hj',he⟩ := mem_filter.mp hj'
  refine ⟨he,le_of_not_gt fun h => ?_⟩
  have hw := (mem_filter.mp (mem_filter.mp hj').1).2.2
  exact hw (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨he,h⟩⟩)

theorem translated_sparse (hf : Select f H N) (hj : 0 < J) (hi : i ∈ colors k) :
    sparse (translated f N H J k q i) (blocked (J*H)) (allowance H k) := by
  intro x hx
  apply le_trans _ (translated_info hf hj hi hx).2
  apply card_le_card_of_injOn (fun y => q*(J*H)+y)
  · intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(translated_info hf hj hi hy).1,by simpa [Nat.add_sub_add_left] using h⟩
  exact fun _ _ _ _ h => Nat.add_left_cancel h

end
end A239428.Thin
