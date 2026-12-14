import R70
namespace A239428.Near
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

abbrev tickets (L R : Finset ℕ) (j : ℕ) :=
  (L ×ˢ R).sigma (fun i => ordered (i.1+i.2-j+1))

theorem charge_pair {N h j w : ℕ} {L R : Finset ℕ} {c : Color} {z : ℕ × ℕ}
    (hf : fits N L R) (hh : j+w ≤ h) (hn : h ≤ N)
    (hz : z ∈ close (labels N h L R c) w) :
    ∃ t ∈ tickets L R j, z.2+t.1.1=2*N+t.2 ∧
      ∃ y, z.1+y=2*N+t.1.2 ∧ endsAt y ∧ deep h y := by
  obtain ⟨hz,h₁,h₂⟩ := mem_filter.mp hz
  obtain ⟨_,_,_,r,hr,_,y,_,he,_,hy,hd⟩ := witness hf (mem_product.mp hz).1
  obtain ⟨_,l,hl,_,_,x,_,ht,_,hx,_⟩ := witness hf (mem_product.mp hz).2
  have hc : N < l+r := (hf (l,r) (mem_product.mpr ⟨hl,hr⟩)).1
  refine ⟨⟨(l,r),x⟩,mem_sigma.mpr ⟨mem_product.mpr ⟨hl,hr⟩,?_⟩,ht,y,he,hy,hd⟩
  change x ∈ ordered (l+r-j+1)
  apply mem_ordered.mpr
  refine ⟨hx,?_⟩
  rw [show l+r-j+1-x=y-(z.2-z.1+j-1) by omega]
  exact hd _ (by omega)

theorem close_bound {N h j w : ℕ} {L R : Finset ℕ} (c : Color)
    (hf : fits N L R) (hh : j+w ≤ h) (hn : h ≤ N) :
    (close (labels N h L R c) w).card ≤
      ∑ i ∈ L ×ˢ R, (ordered (i.1+i.2-j+1)).card := by
  have ht (z) (hz : z ∈ close (labels N h L R c) w) := charge_pair hf hh hn hz
  choose! f hf' he using ht
  rw [← card_sigma]
  apply card_le_card_of_injOn f (fun z hz => hf' z hz)
  intro z hz u hu h
  obtain ⟨hv,y,hy,hy',hd⟩ := he z hz
  obtain ⟨hv',x,hx,hx',hd'⟩ := he u hu
  rw [h] at hv hy
  have h₁ := (mem_filter.mp hz).2
  have h₂ := (mem_filter.mp hu).2
  have ht : x=y := by
    rcases lt_trichotomy x y with h|h|h
    · have := spacing hx' hd h
      omega
    · exact h
    · have := spacing hy' hd' h
      omega
  exact Prod.ext (by omega) (by omega)
end A239428.Near
