import R27
namespace A239428.Wide
open OMA.S_oeis_a239428
open A239428.Ramp (deep)
open Finset
open scoped Classical

def indices (d h : ℕ) : Finset Triple.Index :=
  range h ×ˢ range d ×ˢ range d ×ˢ (univ : Finset (Bool × Bool × Bool))
def candidates (Y m d h : ℕ) := (indices d h).biUnion (Triple.piece Y m)

theorem candidates_bound {K Y X h m d : ℕ} (s : Triple.Settings K Y X h)
    (hm : h ≤ m) (hd : d ≤ h) (hx : m+h < X) :
    ((candidates Y m d h).card:ℝ) ≤ 8*(h:ℝ)*d^2 * Triple.error K Y X := by
  have hh : ∀ i ∈ indices d h, ((Triple.piece Y m i).card:ℝ) ≤ Triple.error K Y X := by
    rintro ⟨a,b,c,p,q,r⟩ hi
    simp only [indices,mem_product,mem_range] at hi
    have ht := Triple.candidate_bound (t := m-a+(c+1)) (j := a+(b+1))
      s (by omega) (by omega) (by omega) (by omega) (by omega) p q r
    exact le_trans (Nat.cast_le.mpr card_image_le) ht
  have hc : (indices d h).card = 8*h*d^2 := by simp [indices];ring
  calc
    _ ≤ ((∑ i ∈ indices d h, (Triple.piece Y m i).card : ℕ):ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      have ht := sum_le_card_nsmul (indices d h) _ _ hh
      rw [nsmul_eq_mul,hc,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
      exact ht

theorem candidate_of_thin {x Y m d h : ℕ} (hx : x ∈ ends m d) (ht : ¬deep h x)
    (hl : Y+h < x) (hu : Y < m-x) : x ∈ candidates Y m d h := by
  obtain ⟨_,⟨h₁,h₂⟩,h₃,h₄⟩ := mem_filter.mp hx
  unfold deep at ht
  push Not at ht
  obtain ⟨i,hi,hf⟩ := ht
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := Triple.transition (by omega : x-i ≤ x)
    (fun he => hf (he.mpr h₁))
  obtain ⟨v,hv₁,hv₂,q,hq⟩ := Triple.transition (by omega : x ≤ x+d) (by tauto)
  obtain ⟨w,hw₁,hw₂,r,hr⟩ := Triple.transition (by omega : m-x ≤ m-x+d) (by tauto)
  let a := x-u
  let b := v-x-1
  let c := w-(m-x)-1
  have ha : a < h := by unfold a;omega
  have hb : b < d := by unfold b;omega
  have hc : c < d := by unfold c;omega
  have ht : m-a+(c+1)-u=w := by unfold a c;omega
  have hj : u+(a+(b+1))=v := by unfold a b;omega
  refine mem_biUnion.mpr ⟨(a,b,c,p,q,r),by simp [indices,ha,hb,hc],?_⟩
  apply mem_image.mpr
  refine ⟨u,?_,by unfold a;omega⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,?_⟩
  · omega
  · omega
  · omega
  · rwa [ht]
  · change Sift.gateAt 0 q (u+(a+(b+1)))
    rwa [hj]

theorem thin_count (m d h Y : ℕ) :
    (thin m d h).card ≤ 2*(Y+h+1) + 2*(candidates Y m d h).card := by
  let B := range (Y+h+1) ∪ candidates Y m d h
  let R := Triple.reflectAt m B
  have hs : thin m d h ⊆ B ∪ R := by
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
    have hy : m-x ∈ ends m d := mem_filter.mpr ⟨swap (mem_filter.mp hx).1,hg.2,
      by rw [show m-(m-x)=x by omega]; exact hg.1⟩
    exact mem_union_right _ (mem_image.mpr ⟨m-x,mem_union_right _
      (candidate_of_thin hy h (by omega) (by omega)),by omega⟩)
  have hl : B.card ≤ Y+h+1+(candidates Y m d h).card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_range _).le _)
  have hr : R.card ≤ B.card := card_image_le
  have ht := (card_le_card hs).trans (card_union_le ..)
  omega
end A239428.Wide
