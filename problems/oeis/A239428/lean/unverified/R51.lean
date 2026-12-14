import Bundle2
namespace A239428.Grid
open OMA.S_oeis_a239428 A239428.Sift A239428.Ramp
open Triple (order depth)
open Finset
open scoped Classical

def Frame (A : ℝ) (N : ℕ) (L R : Finset ℕ) : Prop :=
  ∀ l ∈ L, ∀ r ∈ R, l+r ∈ Four.drops A N

theorem frame_info {A : ℝ} {N l r : ℕ} {L R : Finset ℕ}
    (h : Frame A N L R) (hl : l ∈ L) (hr : r ∈ R) :
    (N < l+r ∧ l+r ≤ 2*N) ∧ Four.High A (l+r) ∧ a (l+r+1) ≤ 1 := by
  obtain ⟨ht,hv⟩ := mem_filter.mp (h l hl r hr)
  exact ⟨mem_Ioc.mp ht,hv⟩

noncomputable def discard (N : ℕ) (R : Finset ℕ) (l r : ℕ) :=
  let I := range (depth (order N))
  I ∪ Triple.reflectAt (l+r) I ∪ R.biUnion (fun j => ordered (l+j+1))

noncomputable def rows (N h : ℕ) (R : Finset ℕ) (l r : ℕ) :=
  thick (l+r) h \ discard N R l r

theorem discarded {A : ℝ} {N l r : ℕ} {L R : Finset ℕ}
    (h : Frame A N L R) (hl : l ∈ L) :
    (discard N R l r).card ≤ 2*depth (order N)+2*R.card := by
  let I := range (depth (order N))
  have hi : (Triple.reflectAt (l+r) I).card ≤ depth (order N) :=
    card_image_le.trans (card_range _).le
  have he : (R.biUnion (fun j => ordered (l+j+1))).card ≤ R.card*2 := by
    apply le_trans card_biUnion_le
    simpa using sum_le_card_nsmul R (fun j => (ordered (l+j+1)).card) 2
      (fun j hj => ordered_small (frame_info h hl hj).2.2)
  unfold discard
  have ht := card_union_le (I ∪ Triple.reflectAt (l+r) I) (R.biUnion (fun j => ordered (l+j+1)))
  have hu := card_union_le I (Triple.reflectAt (l+r) I)
  have : I.card = depth (order N) := card_range _
  change (I ∪ Triple.reflectAt (l+r) I ∪ _).card ≤ _
  omega

theorem rows_info {N h l r x : ℕ} {R : Finset ℕ} (hx : x ∈ rows N h R l r) :
    x ≤ l+r ∧ endsAt x ∧ endsAt (l+r-x) ∧ deep h x ∧ deep h (l+r-x) ∧
    depth (order N) ≤ x ∧ depth (order N) ≤ l+r-x ∧
    ∀ j ∈ R, x ∉ ordered (l+j+1) := by
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp ht
  obtain ⟨_,h₃,h₄⟩ := mem_filter.mp he
  have h₅ := deep_gt h₂
  simp only [discard,mem_union,mem_range,not_or,not_lt,mem_biUnion,not_exists,not_and] at hn
  refine ⟨by omega,h₃,h₄,h₁,h₂,hn.1.1,?_,hn.2⟩
  by_contra! h
  exact hn.1.2 (mem_image.mpr ⟨l+r-x,mem_range.mpr h,by omega⟩)
end A239428.Grid
