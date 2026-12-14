import J72
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

def offsets (H L z : ℕ) := (good (H/4) H).filter fun y => y ≤ z ∧ z ≤ y+L

theorem offset_le (H L z : ℕ) : (offsets H L z).card ≤ L+1 := by
  apply le_trans (b:=(range (L+1)).card) _ (by rw [card_range])
  apply card_le_card_of_injOn (fun y => z-y)
  · intro y hy
    obtain ⟨_,hy,h'⟩ := mem_filter.mp hy
    exact mem_range.mpr (by dsimp; omega)
  · intro y hy x hx he
    have ha := (mem_filter.mp hy).2.1
    have hb := (mem_filter.mp hx).2.1
    dsimp at he
    omega

theorem offset_sum (H L : ℕ) :
    (good (H/4) H).card*(L+1) ≤ ∑ z ∈ Ioc 0 (H+L), (offsets H L z).card := by
  let A := good (H/4) H ×ˢ range (L+1)
  have hm : Set.MapsTo (fun p : ℕ × ℕ => p.1+p.2) ↑A ↑(Ioc 0 (H+L)) := by
    rintro ⟨y,i⟩ h
    obtain ⟨hy,hi⟩ := mem_product.mp h
    have he := mem_Ioc.mp (mem_filter.mp hy).1
    have := mem_range.mp hi
    exact mem_Ioc.mpr (by dsimp at *;omega)
  rw [← card_range (L+1),← card_product,card_eq_sum_card_fiberwise hm]
  apply sum_le_sum
  intro z _
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨y,i⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hy,hi⟩ := mem_product.mp h
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨hy,by dsimp at *;omega⟩
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    simp only at he h₁ h₂
    exact Prod.ext he (by dsimp;omega)

def useful (H L M : ℕ) := (Ioc 0 (H+L)).filter fun z => M ≤ (offsets H L z).card

theorem useful_count (hl : L ≤ H) (h : 4*H*M ≤ (good (H/4) H).card*(L+1)) :
    (good (H/4) H).card ≤ 2*(useful H L M).card := by
  let I := Ioc 0 (H+L)
  have he : ∑ z ∈ I, (offsets H L z).card ≤
      I.card*M + (useful H L M).card*(L+1) := by
    rw [← smul_eq_mul,← sum_const,← smul_eq_mul (useful H L M).card,
      ← sum_const,useful,sum_filter]
    unfold I
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z _
    split
    · exact (offset_le ..).trans (Nat.le_add_left ..)
    · omega
  have ht := (offset_sum H L).trans he
  rw [show I.card=H+L by simp [I]] at ht
  apply le_of_mul_le_mul_right _ (Nat.succ_pos L)
  linarith only [h,ht,Nat.mul_le_mul_right M hl]

end
end A239428.Partial
