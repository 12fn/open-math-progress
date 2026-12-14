import R81
namespace A239428.Valley
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

noncomputable def points (N h q : ℕ) (L R : Finset ℕ) (c : Color) :=
  (L ×ˢ R).biUnion (cloud N h (shifts R q) c)

theorem gap {A : ℝ} {N h q u v : ℕ} {L R : Finset ℕ} {c : Color}
    (hf : rectangleAt A N q L R) (hq : 0 < q)
    (hu : u ∈ points N h q L R c) (hv : v ∈ points N h q L R c)
    (hlt : u < v) (he : u%q=v%q) : u+h < v := by
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
  obtain ⟨_,x,y,_,_,hy,_,_,_,_,hd,_⟩ := label_info (endpoints hf hi).1.2 hu
  obtain ⟨_,a,b,_,ha,_,_,_,_,_,_,hp,hn⟩ := label_info (endpoints hf hj).1.2 hv
  have ht : q ≤ v-u := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hlt.le).mp he)
  by_contra! hh
  apply hn (i.2+(q-1)) (mem_image.mpr ⟨i.2,(mem_product.mp hi).2,rfl⟩)
  apply mem_ordered.mpr
  exact ⟨hp,by rw [show j.1+(i.2+(q-1))+1-a=y-(v-u-q) by omega];exact hd _ (by omega)⟩

theorem packing {A : ℝ} {N h q : ℕ} {L R : Finset ℕ} (c : Color)
    (hf : rectangleAt A N q L R) (hq : 0 < q) (hh : h ≤ N) :
    (points N h q L R c).card * h ≤ 5*N*q := by
  let U := points N h q L R c
  let f := fun z : ℕ × ℕ => (z.1+z.2,z.1%q)
  have hm : Set.MapsTo f ↑(U ×ˢ range h) ↑(range (5*N) ×ˢ range q) := by
    intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
    have he := (label_info (endpoints hf hi).1.2 hu).1
    have ht := mem_range.mp hv
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [f];omega),mem_range.mpr (Nat.mod_lt _ hq)⟩
  have hi : Set.InjOn f ↑(U ×ˢ range h) := by
    intro z hz w hw he
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨hu',hv'⟩ := mem_product.mp hw
    have := mem_range.mp hv
    have := mem_range.mp hv'
    simp only [f,Prod.mk.injEq] at he
    rcases lt_trichotomy z.1 w.1 with h₀|h₀|h₀
    · have := gap hf hq hu hu' h₀ he.2
      omega
    · exact Prod.ext h₀ (by omega)
    · have := gap hf hq hu' hu h₀ he.2.symm
      omega
  have ht := card_le_card_of_injOn _ hm hi
  rw [card_product,card_product,card_range,card_range,card_range] at ht
  exact ht

theorem pack_total {A : ℝ} {N h q : ℕ} {L R : Finset ℕ}
    (hf : rectangleAt A N q L R) (hq : 0 < q) (hh : h ≤ N) :
    (∑ i ∈ L ×ˢ R, free N h L R (shifts R q) i) * h ≤ 20*N*q := by
  unfold free
  rw [sum_comm,sum_mul]
  have he (c : Color) (_ : c ∈ univ) :=
    (Nat.mul_le_mul_right h (solo_packing (L ×ˢ R)
      (cloud N h (shifts R q) c))).trans (packing c hf hq hh)
  apply le_trans (sum_le_sum he)
  rw [sum_const,smul_eq_mul,show (univ : Finset Color).card = 4 by decide]
  exact le_of_eq (by ring)
end A239428.Valley
