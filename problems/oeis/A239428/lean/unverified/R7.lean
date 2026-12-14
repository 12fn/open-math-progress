import R6
namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift A239428.Edge A239428.Lag
open Nat hiding log
open Finset
open Real (log)

def reflectAt (n : ℕ) (A : Finset ℕ) := A.image (fun x => n-x)
def oppositeEnd (n d e : ℕ) := (ordered (n-d-e)).image (·+e)
def spill (n d Y h : ℕ) := carried n d ∪ skin Y (n-d) h

theorem spill_card (n d Y h : ℕ) :
    (spill n d Y h).card ≤ (ordered n).card + (skin Y (n-d) h).card :=
  (card_union_le ..).trans (Nat.add_le_add_right card_image_le _)

theorem one_side {n d e h x Y : ℕ} (hx : x ∈ ordered (n-d)) (hd : d ≤ h) (he : e ≤ h)
    (hn : d+e ≤ n) (h₁ : x ∉ ordered n) (h₂ : x ∉ oppositeEnd n d e) :
    x ∈ spill n d Y h := by
  apply short_run hx hd he hn h₁
  rintro ⟨ht,hy⟩
  have := pos_of_good ht
  apply h₂
  refine mem_image.mpr ⟨x-e,mem_ordered.mpr ⟨ht,?_⟩,by omega⟩
  rwa [show n-d-e-(x-e) = n-d-x by omega]

theorem reflected_card {n e : ℕ} :
    (reflectAt n (ordered (n-e))).card = (ordered (n-e)).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have h₁ := pos_of_good (mem_ordered.mp hx).2
  have h₂ := pos_of_good (mem_ordered.mp hy).2
  change n-x = n-y at he
  omega

theorem meet (n d e : ℕ) :
    ordered (n-d) ∩ reflectAt n (ordered (n-e)) ⊆ ordered n := by
  intro x hx
  obtain ⟨hx,hyimp⟩ := mem_inter.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hyimp
  have := pos_of_good (mem_ordered.mp hy).2
  exact mem_ordered.mpr ⟨(mem_ordered.mp hx).1,
    by rw [show n-(n-y)=y by omega];exact (mem_ordered.mp hy).1⟩

theorem cover {n d e h : ℕ} (Y : ℕ) (hd : d ≤ h) (he : e ≤ h) (hn : d+e ≤ n) :
    ordered (n-d) ∪ reflectAt n (ordered (n-e)) ⊆
      ordered n ∪ oppositeEnd n d e ∪ spill n d Y h ∪ reflectAt n (spill n e Y h) := by
  intro x hx
  by_cases ha : x ∈ ordered n
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ ha))
  by_cases hb : x ∈ oppositeEnd n d e
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hb))
  rcases mem_union.mp hx with ha'|hb'
  · exact mem_union_left _ (mem_union_right _ (one_side ha' hd he hn ha hb))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
  apply mem_union_right
  refine mem_image.mpr ⟨y,one_side hy he hd (by omega) (fun h => ha (swap h)) ?_,rfl⟩
  intro hh
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
  have := pos_of_good (mem_ordered.mp hz).2
  apply hb
  refine mem_image.mpr ⟨n-e-d-z,?_,by omega⟩
  rw [show n-d-e=n-e-d by omega]
  exact swap hz

theorem adjacent_nat {n d e h : ℕ} (Y : ℕ) (hd : d ≤ h) (he : e ≤ h) (hn : d+e ≤ n) :
    (ordered (n-d)).card + (ordered (n-e)).card ≤
      (ordered (n-d-e)).card + 4*(ordered n).card +
        (skin Y (n-d) h).card + (skin Y (n-e) h).card := by
  let A := ordered n
  let B := oppositeEnd n d e
  let L := spill n d Y h
  let R := reflectAt n (spill n e Y h)
  have h₁ : B.card ≤ (ordered (n-d-e)).card := card_image_le
  have h₂ : L.card ≤ (ordered n).card + (skin Y (n-d) h).card := spill_card ..
  have h₃ : R.card ≤ (ordered n).card + (skin Y (n-e) h).card :=
    card_image_le.trans (spill_card ..)
  have hu := card_le_card (cover Y hd he hn)
  have hi := card_le_card (meet n d e)
  have hh := card_union_add_card_inter (ordered (n-d)) (reflectAt n (ordered (n-e)))
  rw [reflected_card] at hh
  have h₄ := card_union_le A B
  have h₅ := card_union_le (A ∪ B) L
  have h₆ := card_union_le (A ∪ B ∪ L) R
  change _ ≤ (A ∪ B ∪ L ∪ R).card at hu
  unfold A at *
  omega

noncomputable def count (n : ℕ) : ℝ := (ordered n).card

theorem adjacent {K Y X h n d e : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X) (hd : d ≤ h) (he : e ≤ h) :
    count (n-d) + count (n-e) ≤ count (n-(d+e)) + 4*count n + 2*budget K Y X h := by
  have hv := Nat.cast_le (α := ℝ) |>.mpr (adjacent_nat (n := n) Y hd he (by omega))
  push_cast at hv
  unfold count
  rw [show n-(d+e)=n-d-e by omega]
  linarith only [hv,skin_bound s (by omega : h ≤ n-d) (by omega),
    skin_bound s (by omega : h ≤ n-e) (by omega)]
end A239428.Triple
