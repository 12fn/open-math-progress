import R63
namespace A239428.Grid
open Translates
open Finset

def shifts (D : Finset ℕ) (r : ℕ) := D.image fun d => d-r

theorem shift_degree {D : Finset ℕ} {N r : ℕ}
    (hd : D ⊆ Ioc N (2*N)) (hr : r ≤ N) :
    shifts D r ⊆ range (2*N+1) ∧ (shifts D r).card = D.card ∧
    ∀ l ∈ shifts D r, l+r ∈ D := by
  refine ⟨?_,?_,?_⟩
  · intro l hl
    obtain ⟨d,h,rfl⟩ := mem_image.mp hl
    have := mem_Ioc.mp (hd h)
    exact mem_range.mpr (by omega)
  · apply Finset.card_image_of_injOn
    intro x hx y hy he
    have := mem_Ioc.mp (hd hx)
    have := mem_Ioc.mp (hd hy)
    change x-r=y-r at he
    omega
  · intro l hl
    obtain ⟨d,h,rfl⟩ := mem_image.mp hl
    rwa [Nat.sub_add_cancel (by have := mem_Ioc.mp (hd h);omega)]

theorem choose_shift {D T U : Finset ℕ} {N b h : ℕ} (hn : 0 < N) (_hb : 0 < b)
    (hd : D ⊆ Ioc N (2*N)) (hd' : N ≤ D.card*b) (hh : 2*h ≤ D.card)
    (ht : ∀ r ∈ T, r ≤ N) (hu : U.card < h) :
    ∃ l ∉ U, T.card ≤ (6*b)*(retain T (shifts D) l).card := by
  let E := range (2*N+1) \ U
  have hc : D.card ≤ N := (card_le_card hd).trans (by rw [Nat.card_Ioc];omega)
  have he : 0 < E.card := by
    have ht := le_card_sdiff U (range (2*N+1))
    rw [card_range] at ht
    unfold E
    omega
  obtain ⟨l,hl,hm⟩ := exists_max_image E (fun i => (retain T (shifts D) i).card) (card_pos.mp he)
  have ht' (r) (hr : r ∈ T) : D.card ≤ 2*(shifts D r ∩ E).card := by
    obtain ⟨hs,hc,_⟩ := shift_degree hd (ht _ hr)
    have hs' : shifts D r \ U ⊆ shifts D r ∩ E := by
      intro j hj
      obtain ⟨hj,h'⟩ := mem_sdiff.mp hj
      exact mem_inter.mpr ⟨hj,mem_sdiff.mpr ⟨hs hj,h'⟩⟩
    have hh := (le_card_sdiff U _).trans (card_le_card hs')
    omega
  have h₁ := sum_le_sum ht'
  rw [sum_const,smul_eq_mul,← mul_sum,← incident] at h₁
  have h₂ := sum_le_card_nsmul E _ _ hm
  rw [smul_eq_mul] at h₂
  have h₃ : E.card ≤ 3*N := (card_le_card (show E ⊆ range (2*N+1) from sdiff_subset)).trans
    (by rw [card_range];omega)
  have h₄ := h₂.trans (Nat.mul_le_mul_right _ h₃)
  refine ⟨l,(mem_sdiff.mp hl).2,Nat.le_of_mul_le_mul_left ?_ hn⟩
  linarith only [Nat.mul_le_mul_right b h₁,Nat.mul_le_mul_right b h₄,
    Nat.mul_le_mul_right T.card hd']
end A239428.Grid
