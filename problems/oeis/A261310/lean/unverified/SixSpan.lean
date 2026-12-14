import SixProduct
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem five_parity (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=5)
    (hf : ∀ x ∈ S, 1<x) : l.length+1 ≤ (2^77+2)*708600 := by
  by_cases hh : 7^5 < l.length+1
  case neg => omega
  have hn : S.Nonempty := card_pos.mp (by omega)
  let R := S.max' hn
  have hr : R ∈ S := max'_mem _ _
  have hp := hf R hr
  have hd := h.five_shift hl hs hf hh hp.bot_lt (fun x hx => le_max' S x hx)
  have hc : l.count R ≤ 2^77+1 := by
    have he := h.stride_count (s:=2) (by
      intro x hx
      have h2 : ¬2 ∣ x := fun hd => absurd ((h.letter_info hx).2.of_dvd_left hd) (by decide)
      omega) R
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*R)
    omega
  have hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) → u.length+1 ≤ 708600 := by
    intro d u hu ha
    exact Nat.succ_le_succ (hu.four_length ha (by rw [card_erase_of_mem hr,hs])
      (fun x hx => hf _ (mem_erase.mp hx).2))
  exact (h.divide_at hl hb).trans (Nat.mul_le_mul_right _ (by omega))

theorem six_span (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=6)
    (hf : ∀ x ∈ S, 1<x) (hd : 2^98 < l.length+1) : distance l < 2^212 := by
  obtain ⟨R,hr,hp⟩ := h.six_product hl hs hf hd
  let M := ∏ i ∈ S.erase R, i
  have hm : 0 < M := prod_pos (fun i hi => (hf _ (mem_erase.mp hi).2).bot_lt)
  have hs' : (S.erase R).card=5 := by rw [card_erase_of_mem hr,hs]
  have hh : shortLight (S.erase R) M ((2^77+2)*708600) := by
    intro d u hw hu
    exact ⟨hw.under (fun i hi => dvd_prod_of_mem (fun i => i) (hu _ hi)) hm,
      hw.five_parity hu hs' (fun x hx => hf _ (mem_erase.mp hx).2)⟩
  have hv : R < M := by
    by_contra! hh'
    have hc := h.max_once (R:=R) hh (by
      intro x hx
      by_cases he : x=R
      · exact .inl he
      exact .inr (mem_erase.mpr ⟨he,hl x hx⟩)) hh'
    have := h.divide_at (R:=R) hl (B:=(2^77+2)*708600) (fun hw hu => (hh hw hu).2)
    omega
  have he := h.under (d:=∏ i ∈ S, i) (fun i hi => dvd_prod_of_mem (fun i => i) (hl i hi))
    (prod_pos fun i hi => (hf _ hi).bot_lt)
  rw [←mul_prod_erase _ (fun i => i) hr] at he
  exact he.trans_le ((Nat.mul_le_mul (hv.le.trans hp) hp).trans (by decide))
end ZeroSpacing.Word
