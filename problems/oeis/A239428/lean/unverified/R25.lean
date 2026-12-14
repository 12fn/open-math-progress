import R24
namespace A239428.Ramp
open OMA.S_oeis_a239428 A239428.Sift
open Finset
open scoped Classical

theorem criterion (h : ∀ m ≥ 1000001, ∃ d : ℕ,
    (ordered (m-d)).card + (d+1)*(4 + (thin m d).card) < (d+1)*(ordered m).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hi|hi
  · exact Seg.through_million hn hi
  obtain ⟨d,hd⟩ := h (n-1) (by omega)
  by_contra! ha
  have hr := ramp (n-1) (le_refl d)
  rw [Nat.sub_add_cancel (by omega)] at hr
  exact hd.not_ge (hr.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (by have := ordered_small ha;omega)) _))

abbrev Index := ℕ × Bool × Bool × Bool
def indices (h : ℕ) : Finset Index :=
  range h ×ˢ (univ : Finset (Bool × Bool × Bool))
def piece (Y m : ℕ) (i : Index) :=
  let (a,p,q,r) := i
  (Triple.candidates Y (m-a+1) (a+1) p q r).image (·+a)
def candidates (Y m h : ℕ) := (indices h).biUnion (piece Y m)

theorem candidates_bound {K Y X h m : ℕ} (s : Triple.Settings K Y X h)
    (hm : h ≤ m) (hx : m+1 < X) :
    ((candidates Y m h).card:ℝ) ≤ 8*(h:ℝ) * Triple.error K Y X := by
  have hh : ∀ i ∈ indices h, ((piece Y m i).card:ℝ) ≤ Triple.error K Y X := by
    rintro ⟨a,p,q,r⟩ hi
    simp only [indices,mem_product,mem_range] at hi
    have ht := Triple.candidate_bound (t := m-a+1) (j := a+1)
      s (by omega) (by omega) (by omega) (by omega) (by omega) p q r
    exact le_trans (Nat.cast_le.mpr card_image_le) ht
  have hc : (indices h).card = 8*h := by simp [indices];ring
  calc
    _ ≤ ((∑ i ∈ indices h, (piece Y m i).card : ℕ):ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      have ht := sum_le_card_nsmul (indices h) _ _ hh
      rw [nsmul_eq_mul,hc,Nat.cast_mul,Nat.cast_ofNat] at ht
      exact ht

theorem end_gate {x : ℕ} (hx : endsAt x) : ∃ p, gateAt 0 p (x+1) := by
  have he : Edge.fall (x+1) := by simpa [Edge.fall,endsAt] using hx
  rcases event_choice ((Edge.reversal _).mpr (Or.inr he)) with hp | hp
  · exact ⟨false,hp⟩
  · exact ⟨true,hp⟩

theorem candidate_of_thin {x Y m h : ℕ} (hx : x ∈ ends m) (ht : ¬deep h x)
    (hl : Y+h < x) (hu : Y < m-x) : x ∈ candidates Y m h := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
  unfold deep at ht
  push Not at ht
  obtain ⟨i,hi,hf⟩ := ht
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := Triple.transition (by omega : x-i ≤ x)
    (fun he => hf (he.mpr h₁.1))
  obtain ⟨q,hq⟩ := end_gate h₁
  obtain ⟨r,hr⟩ := end_gate h₂
  let a := x-u
  have ha : a < h := by unfold a;omega
  have ht : m-a+1-u=m-x+1 := by unfold a;omega
  have hj : u+(a+1)=x+1 := by unfold a;omega
  refine mem_biUnion.mpr ⟨(a,p,q,r),by simp [indices,ha],?_⟩
  apply mem_image.mpr
  refine ⟨u,?_,by unfold a;omega⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,?_⟩
  · omega
  · omega
  · omega
  · rwa [ht]
  · change gateAt 0 q (u+(a+1))
    rwa [hj]

theorem thin_count (m h Y : ℕ) :
    (thin m h).card ≤ 2*(Y+h+1) + 2*(candidates Y m h).card := by
  let B := range (Y+h+1) ∪ candidates Y m h
  let R := Triple.reflectAt m B
  have hs : thin m h ⊆ B ∪ R := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have hg := (mem_filter.mp hx).2
    have he := pos_of_good hg.2.1
    by_cases hl : x ≤ Y+h
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
    by_cases hu : m-x ≤ Y+h
    · exact mem_union_right _ (mem_image.mpr
        ⟨m-x,mem_union_left _ (mem_range.mpr (by omega)),by omega⟩)
    rcases ht with h|h
    · exact mem_union_left _ (mem_union_right _ (candidate_of_thin hx h (by omega) (by omega)))
    have hy : m-x ∈ ends m := mem_filter.mpr ⟨swap (mem_filter.mp hx).1,hg.2,
      by rw [show m-(m-x)=x by omega]; exact hg.1⟩
    exact mem_union_right _ (mem_image.mpr ⟨m-x,mem_union_right _
      (candidate_of_thin hy h (by omega) (by omega)),by omega⟩)
  have hl : B.card ≤ Y+h+1+(candidates Y m h).card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_range _).le _)
  have hr : R.card ≤ B.card := card_image_le
  have ht := (card_le_card hs).trans (card_union_le ..)
  omega
end A239428.Ramp
