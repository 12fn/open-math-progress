import R14
namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift
open Nat hiding log
open Finset
open Real (log)

abbrev Index := ℕ × ℕ × ℕ × ℕ × Bool × Bool × Bool × Bool
def indices (h : ℕ) : Finset Index :=
  range h ×ˢ range h ×ˢ range h ×ˢ range h ×ˢ (univ : Finset (Bool × Bool × Bool × Bool))
def piece (Y m : ℕ) (i : Index) :=
  let (a,b,c,f,p,q,r,s) := i
  (candidates Y (m-a-c) (a+(b+1)) (c+(f+1)) p q r s).image (·+a)
def exceptions (Y m h : ℕ) := (indices h).biUnion (piece Y m)

theorem index_card (h : ℕ) : (indices h).card = 16*h^4 := by
  simp [indices]
  ring

theorem count_exceptions {K Y X h m : ℕ} (s : Settings K Y X h)
    (hm : 2*h+2 ≤ m) (hx : m < X) :
    ((exceptions Y m h).card:ℝ) ≤ 16*(h:ℝ)^4 * error K Y X := by
  have hh : ∀ i ∈ indices h, ((piece Y m i).card:ℝ) ≤ error K Y X := by
    rintro ⟨a,b,c,f,p,q,r,u⟩ hi
    simp only [indices,mem_product,mem_range] at hi
    have ht := candidate_bound (t := m-a-c) (j := a+(b+1)) (k := c+(f+1))
      s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) p q r u
    exact le_trans (Nat.cast_le.mpr card_image_le) ht
  calc
    _ ≤ ((∑ i ∈ indices h, (piece Y m i).card : ℕ):ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      have ht := sum_le_card_nsmul (indices h) _ _ hh
      rw [nsmul_eq_mul,index_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
      exact ht

theorem flank {x d e h : ℕ} (hd : d ≤ h) (he : e ≤ h)
    (hx : (intervalCount x).Prime)
    (ha : ¬(intervalCount (x-d)).Prime) (hb : ¬(intervalCount (x+e)).Prime) :
    ∃ a < h, ∃ b < h, ∃ p q : Bool, gateAt 0 p (x-a) ∧ gateAt (a+(b+1)) q (x-a) := by
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := Triple.transition (by omega : x-d ≤ x) (by tauto)
  obtain ⟨v,hv₁,hv₂,q,hq⟩ := Triple.transition (by omega : x ≤ x+e) (by tauto)
  refine ⟨x-u,by omega,v-x-1,by omega,p,q,?_,?_⟩
  · rwa [show x-(x-u)=u by omega]
  · change gateAt 0 q (x-(x-u)+(x-u+(v-x-1+1)))
    rwa [show x-(x-u)+(x-u+(v-x-1+1))=v by omega]

theorem four_events {m d e h x Y : ℕ} (hx : x ∈ ordered m)
    (hd : d ≤ h) (he : e ≤ h) (hl : Y+h < x) (hu : Y+h < m-x)
    (h₁ : x ∉ ordered (m-d)) (h₂ : x ∉ ordered (m+e))
    (h₃ : m-x ∉ ordered (m-d)) (h₄ : m-x ∉ ordered (m+e)) :
    x ∈ exceptions Y m h := by
  obtain ⟨hx',hy'⟩ := mem_ordered.mp hx
  have ht : ¬ (intervalCount (x-d)).Prime := by
    intro hh
    exact h₃ (mem_ordered.mpr ⟨hy',by rwa [show m-d-(m-x)=x-d by omega]⟩)
  have ht' : ¬ (intervalCount (x+e)).Prime := by
    intro hh
    exact h₄ (mem_ordered.mpr ⟨hy',by rwa [show m+e-(m-x)=x+e by omega]⟩)
  have hv : ¬ (intervalCount (m-x-d)).Prime := by
    intro hh
    exact h₁ (mem_ordered.mpr ⟨hx',by rwa [show m-d-x=m-x-d by omega]⟩)
  have hv' : ¬ (intervalCount (m-x+e)).Prime := by
    intro hh
    exact h₂ (mem_ordered.mpr ⟨hx',by rwa [show m+e-x=m-x+e by omega]⟩)
  obtain ⟨a,ha,b,hb,p,q,hp,hq⟩ := flank hd he hx' ht ht'
  obtain ⟨c,hc,f,hf,r,s,hr,hs⟩ := flank hd he hy' hv hv'
  refine mem_biUnion.mpr ⟨(a,b,c,f,p,q,r,s),by simp [indices,ha,hb,hc,hf],?_⟩
  apply mem_image.mpr
  refine ⟨x-a,?_,by omega⟩
  have hh : m-a-c-(x-a)=m-x-c := by omega
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,hq⟩,?_⟩
  · omega
  · omega
  · omega
  · rwa [hh]
  · rwa [hh]
end A239428.Four
