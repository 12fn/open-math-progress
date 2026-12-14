import R5
namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift A239428.Edge A239428.Lag
open Nat hiding log
open Finset
open Real (log)

def skin (Y m h : ℕ) :=
  range (Y+h+1) ∪ (range (Y+1)).image (fun y => m-y) ∪ exceptions Y m h

noncomputable def budget (K Y X h : ℕ) : ℝ :=
  2*Y+h+2+8*(h:ℝ)^3 * error K Y X

theorem skin_bound {K Y X h m : ℕ} (s : Settings K Y X h)
    (hm : h ≤ m) (hx : m+h < X) :
    ((skin Y m h).card:ℝ) ≤ budget K Y X h := by
  let L := range (Y+h+1)
  let R := (range (Y+1)).image (fun y => m-y)
  have hl : L.card = Y+h+1 := card_range _
  have hr : R.card ≤ Y+1 := card_image_le.trans_eq (card_range _)
  have hg : (skin Y m h).card ≤ 2*Y+h+2+(exceptions Y m h).card := by
    have h₁ := card_union_le L R
    have h₂ := card_union_le (L ∪ R) (exceptions Y m h)
    change (L ∪ R ∪ exceptions Y m h).card ≤ _
    omega
  have ha := Nat.cast_le (α := ℝ) |>.mpr hg
  push_cast at ha
  unfold budget
  linarith only [ha,count_exceptions s le_rfl hm hx]

def carried (n d : ℕ) := (ordered n).image (fun y => n-d-y)

theorem short_run {n d e h x Y : ℕ} (hx : x ∈ ordered (n-d)) (hd : d ≤ h) (he : e ≤ h)
    (hn : d+e ≤ n) (h₁ : x ∉ ordered n)
    (h₂ : ¬ ((intervalCount (x-e)).Prime ∧ (intervalCount (n-d-x)).Prime)) :
    x ∈ carried n d ∪ skin Y (n-d) h := by
  have hdx := pos_of_good (mem_ordered.mp hx).2
  by_cases hmem : n-d-x ∈ ordered n
  · exact mem_union_left _ (mem_image.mpr ⟨_,hmem,by omega⟩)
  apply mem_union_right
  by_cases hl : x ≤ Y+h
  · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
  by_cases hu : n-d-x ≤ Y
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨n-d-x,mem_range.mpr (by omega),by omega⟩))
  apply mem_union_right
  obtain ⟨hb,hc⟩ := mem_ordered.mp hx
  have ha : ¬ (intervalCount (x-e)).Prime := fun ht => h₂ ⟨ht,hc⟩
  have hd' : ¬ (intervalCount (n-d+d-x)).Prime := by
    rw [Nat.sub_add_cancel (by omega)]
    exact fun ht => h₁ (mem_ordered.mpr ⟨hb,ht⟩)
  have h₀ : ¬ (intervalCount (x+d)).Prime := by
    intro hp
    apply hmem
    exact mem_ordered.mpr ⟨hc,by rwa [show n-(n-d-x)=x+d by omega]⟩
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := transition (by omega : x-e ≤ x) (by tauto)
  obtain ⟨v,hv₁,hv₂,q,hq⟩ := transition (by omega : x ≤ x+d) (by tauto)
  obtain ⟨w,hw₁,hw₂,r,hr⟩ := transition (by omega : n-d-x ≤ n-d+d-x) (by tauto)
  let a := x-u
  let b := v-x-1
  let c := w-(n-d-x)-1
  have h₃ : a < h := by unfold a;omega
  have h₄ : b < h := by unfold b;omega
  have h₅ : c < h := by unfold c;omega
  have ht : n-d-a+(c+1)-u = w := by unfold a c;omega
  have hj : u+(a+(b+1))=v := by unfold a b;omega
  have ht' : gateAt (a+(b+1)) q u := by
    change gateAt 0 q (u+(a+(b+1)))
    rwa [hj]
  refine mem_biUnion.mpr ⟨(a,b,c,p,q,r),by simp [indices,h₃,h₄,h₅],?_⟩
  apply mem_image.mpr
  refine ⟨u,?_,by unfold a;omega⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,ht'⟩
  · omega
  · omega
  · omega
  · rwa [ht]
end A239428.Triple
