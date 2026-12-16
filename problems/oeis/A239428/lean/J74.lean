import J73
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

def rich (N M : ℕ) := (Ioc N (6*N)).filter fun t => M ≤ a t

theorem from_offsets (hn : 0 < N) (hh : H ≤ N) (hx : x ∈ long N L)
    (z : ℕ) : (offsets H L z).card ≤ a (x+z) := by
  obtain ⟨hx',_,hp,_⟩ := enter_info hn (Finset.mem_sdiff.mp hx).1
  apply card_le_card
  intro y hy
  obtain ⟨hy,hz,hz'⟩ := mem_filter.mp hy
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have := mem_Ioc.mp hy
  refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),hy',?_⟩
  rwa [show x+z-y=x+(z-y) by omega,stays hn hx _ (by omega)]

theorem at_long (hn : 0 < N) (hh : H ≤ N) (hl : L ≤ H) (hx : x ∈ long N L)
    (hz : z ∈ useful H L M) : x+z ∈ rich N M := by
  obtain ⟨hx',hx'',_⟩ := enter_info hn (Finset.mem_sdiff.mp hx).1
  obtain ⟨hz,ht⟩ := mem_filter.mp hz
  have := mem_Ioc.mp hz
  exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),ht.trans (from_offsets hn hh hx _)⟩

theorem band (hh : 0 < H) (hl : L ≤ H)
    (hx : (j-1)*H < x ∧ x ≤ j*H) (hz : z ∈ useful H L M) :
    j ≤ (x+z)/H+1 ∧ (x+z)/H+1-j < 4 := by
  have hu := mem_Ioc.mp (mem_filter.mp hz).1
  have h₁ : j-1 ≤ (x+z)/H := (Nat.le_div_iff_mul_le hh).mpr (by omega)
  have h₂ : (x+z)/H < j+3 := (Nat.div_lt_iff_lt_mul hh).mpr (by rw [add_mul];omega)
  omega

theorem from_cells (hn : 0 < N) (hh : H ≤ N) (hp : 0 < H) (hl : L ≤ H) :
    (cells N H L).card*(useful H L M).card ≤ (rich N M).card*4 := by
  have he (j) (hj : j ∈ cells N H L) : ∃ x, x ∈ long N L ∧ (j-1)*H < x ∧ x ≤ j*H :=
    (mem_filter.mp hj).2.2
  choose! f hf using he
  rw [← card_product,← card_range 4,← card_product]
  apply card_le_card_of_injOn (fun p => (f p.1+p.2,(f p.1+p.2)/H+1-p.1))
  · rintro ⟨j,z⟩ h
    obtain ⟨hj,hz⟩ := mem_product.mp h
    exact mem_product.mpr ⟨at_long hn hh hl (hf j hj).1 hz,
      mem_range.mpr (band hp hl (hf j hj).2 hz).2⟩
  · rintro ⟨j,z⟩ h ⟨i,y⟩ h' he
    obtain ⟨hj,hz⟩ := mem_product.mp h
    obtain ⟨hi,hy⟩ := mem_product.mp h'
    have ha := (band hp hl (hf j hj).2 hz).1
    have hb := (band hp hl (hf i hi).2 hy).1
    simp only [Prod.mk.injEq] at he
    dsimp only at ha hb
    rw [he.1] at ha
    have he' := he.2
    rw [he.1] at he'
    have : i=j := by omega
    subst i
    exact Prod.ext rfl (by dsimp;omega)

end
end A239428.Partial
