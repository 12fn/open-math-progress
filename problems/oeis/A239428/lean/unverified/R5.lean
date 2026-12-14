import R4
namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift A239428.Edge A239428.Lag
open Nat hiding log
open Finset
open Real (log)

theorem transition {b t : ℕ} (h : b ≤ t)
    (h' : ¬ ((intervalCount b).Prime ↔ (intervalCount t).Prime)) :
    ∃ u, b < u ∧ u ≤ t ∧ ∃ a : Bool, gateAt 0 a u := by
  induction t, h using Nat.le_induction with
  | base => exact False.elim (h' Iff.rfl)
  | succ t ht ih =>
    by_cases he : (intervalCount t).Prime ↔ (intervalCount (t+1)).Prime
    · obtain ⟨u,hb,hu,hg⟩ := ih (fun h => h' (h.trans he))
      exact ⟨u,hb,by omega,hg⟩
    have hh : event (t+1) := by
      rw [reversal]
      simp only [rise,fall,Nat.add_sub_cancel]
      tauto
    rcases event_choice hh with hh | hh
    · exact ⟨_,by omega,le_rfl,false,hh⟩
    · exact ⟨_,by omega,le_rfl,true,hh⟩

theorem exception_of_mixed {m d x Y : ℕ} (hx : x ∈ opposite m d)
    (hl : Y+d < x) (hu : Y < m-x) (he : m-x ∉ ordered (m+d)) :
    x ∈ exceptions Y m d := by
  obtain ⟨_,⟨ha,hb⟩,hc,hd⟩ := mem_filter.mp hx
  rw [show m+d-x-d = m-x by omega] at hc
  have h₀ : ¬ (intervalCount (x+d)).Prime := by
    intro hp
    apply he
    exact mem_ordered.mpr ⟨hc,by rwa [show m+d-(m-x)=x+d by omega]⟩
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := transition (by omega : x-d ≤ x) (by tauto)
  obtain ⟨v,hv₁,hv₂,q,hq⟩ := transition (by omega : x ≤ x+d) (by tauto)
  obtain ⟨w,hw₁,hw₂,r,hr⟩ := transition (by omega : m-x ≤ m+d-x) (by tauto)
  let a := x-u
  let b := v-x-1
  let c := w-(m-x)-1
  have h₁ : a < d := by unfold a;omega
  have h₂ : b < d := by unfold b;omega
  have h₃ : c < d := by unfold c;omega
  have ht : m-a+(c+1)-u = w := by unfold a c;omega
  have hj : u+(a+(b+1))=v := by unfold a b;omega
  have ht' : gateAt (a+(b+1)) q u := by
    change gateAt 0 q (u+(a+(b+1)))
    rwa [hj]
  refine mem_biUnion.mpr ⟨(a,b,c,p,q,r),by simp [indices,h₁,h₂,h₃],?_⟩
  apply mem_image.mpr
  refine ⟨u,?_,by unfold a;omega⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,ht'⟩
  · omega
  · omega
  · omega
  · rwa [ht]

theorem mixed_card (Y m d : ℕ) :
    (opposite m d).card ≤ (ordered (m+d)).card + (Y+d+1) + (Y+1) + (exceptions Y m d).card := by
  let A := (ordered (m+d)).image (fun y => m-y)
  let L := range (Y+d+1)
  let R := (range (Y+1)).image (fun y => m-y)
  have hs : opposite m d ⊆ A ∪ L ∪ R ∪ exceptions Y m d := by
    intro x hx
    by_cases h : x ≤ Y+d
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_range.mpr (by omega))))
    have h₀ : x ≤ m := by
      have hh := pos_of_good (mem_filter.mp hx).2.2.1
      omega
    by_cases h' : m-x ≤ Y
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨m-x,mem_range.mpr (by omega),by omega⟩))
    by_cases he : m-x ∈ ordered (m+d)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨m-x,he,by omega⟩)))
    exact mem_union_right _ (exception_of_mixed hx (by omega) (by omega) he)
  have h₁ : A.card ≤ (ordered (m+d)).card := card_image_le
  have h₂ : L.card = Y+d+1 := card_range _
  have h₃ : R.card ≤ Y+1 := card_image_le.trans_eq (card_range _)
  have h₄ := card_le_card hs
  have h₅ := card_union_le A L
  have h₆ := card_union_le (A ∪ L) R
  have h₇ := card_union_le (A ∪ L ∪ R) (exceptions Y m d)
  omega

theorem growth {K Y X h m d : ℕ} (s : Settings K Y X h)
    (hd : d ≤ h) (hm : d ≤ m) (hx : m+d < X) :
    2*((ordered m).card:ℝ) ≤ (ordered (m-d)).card + 3*((ordered (m+d)).card:ℝ) +
      4*Y + 2*d + 4 + 16*(d:ℝ)^3 * error K Y X := by
  have ht := Lag.lag_diff hm
  have hs := mixed_card Y m d
  have hg : 2*(ordered m).card ≤ (ordered (m-d)).card + 3*(ordered (m+d)).card +
      4*Y + 2*d + 4 + 2*(exceptions Y m d).card := by omega
  have hl := Nat.cast_le (α := ℝ) |>.mpr hg
  push_cast at hl
  linarith only [hl,count_exceptions s hd hm hx]
end A239428.Triple
#print axioms A239428.Triple.growth
