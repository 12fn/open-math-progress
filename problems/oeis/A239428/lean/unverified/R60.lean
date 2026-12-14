import R59
namespace A239428.Grid
open Finset
open Triple (order)
open scoped Classical

noncomputable def bill (N h : ℕ) := (h:ℝ)^2*(2*err4 N)+4*h*err3 N

noncomputable def free (N h : ℕ) (L R T : Finset ℕ) (i : Cell) : ℕ :=
  ∑ c : Color, (solo (L ×ˢ R) (cloud N h T c) i).card

theorem overhead {N h : ℕ} {L R T : Finset ℕ} {i : Cell} (c : Color)
    (hk : 1600 ≤ order N) (hf : ∀ i ∈ L ×ˢ R, i.1+i.2 ≤ 2*N) (hl : L.card = h) (hr : R.card = h)
    (hi : i ∈ L ×ˢ R) :
    ((cloud N h T c i).card:ℝ) ≤ (solo (L ×ˢ R) (cloud N h T c) i).card + bill N h := by
  let F := cloud N h T c
  have hs := Nat.cast_le (α := ℝ) |>.mpr (solo_cover (L ×ˢ R) F i)
  rw [Nat.cast_add,Nat.cast_sum] at hs
  apply hs.trans
  apply add_le_add le_rfl
  rw [bill,← charge_sum hl hr hi]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset i (L ×ˢ R))
    (fun j _ _ => charge_nonneg N i j))
  apply sum_le_sum
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨ht,hu⟩ := overlap (h := h) (R := T) (c := c) hk
    (hf _ hi) (hf _ hj)
  have ht' := ht hne.symm
  have h₀ : 0 ≤ err3 N := Triple.error_nonneg ..
  have h₁ : 0 ≤ err4 N := by unfold err4 Four.error;positivity
  unfold F charge
  split_ifs with h₁' h₂' h₂'
  · linarith
  · linarith
  · linarith
  · simpa using hu h₁' h₂'

theorem row_bill {N h : ℕ} {L R T : Finset ℕ} {i : Cell}
    (hk : 1600 ≤ order N) (hf : ∀ i ∈ L ×ˢ R, i.1+i.2 ≤ 2*N) (hl : L.card = h) (hr : R.card = h)
    (hi : i ∈ L ×ˢ R) :
    ((rows N h T i.1 i.2).card:ℝ) ≤ free N h L R T i + 4*bill N h := by
  have he := hf _ hi
  have ht := Nat.cast_le (α := ℝ) |>.mpr
    (color_cover (N := N) (h := h) (R := T) (i := i) (by omega))
  rw [Nat.cast_sum] at ht
  apply ht.trans
  apply le_trans (sum_le_sum fun c _ => overhead (T := T) c hk hf hl hr hi)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,free,Nat.cast_sum]
  simp [Color]

theorem free_bound {N h : ℕ} {L R : Finset ℕ} {A : ℝ}
    (hf : Frame A N L R) (hh : h ≤ N) :
    (∑ i ∈ L ×ˢ R, free N h L R R i) * h ≤ 20*N := by
  unfold free
  rw [sum_comm,sum_mul]
  have he (c : Color) (_ : c ∈ univ) :=
    (Nat.mul_le_mul_right h (solo_packing (L ×ˢ R) (cloud N h R c))).trans (packing c hf hh)
  apply le_trans (sum_le_sum he)
  simp [Color]
  omega
end A239428.Grid
