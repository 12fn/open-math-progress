import FivePeel
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem five_shift (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=5)
    (hf : ∀ x ∈ S, 1<x) (hh : 7^5 < l.length+1) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R) :
    distance l ≤ 2^78*R := by
  by_contra! hd
  obtain ⟨x,A₄,hx,hx',c₄,a₄,f₄,p₄⟩ := h.five_floor hl hs hf hh
  obtain ⟨y,A₃,hy,hy',c₃,a₃,f₃,p₃⟩ := h.next_cap (m:=3) (k:=1) hl hd hr hb a₄ c₄
    (by decide) f₄ (by decide) (by decide) (by decide) (by
      intro d w hw ha
      have := hw.size _ ha
      rw [card_sdiff_of_subset a₄,hs,c₄] at this
      exact this.trans (by decide))
  change y ≤ 16000 at hy'
  change ∀ z ∈ S \ A₃, z ≤ 16000 at f₃
  obtain ⟨z,A₂,hz,hz',c₂,a₂,f₂,p₂⟩ := h.next_cap (m:=2) (k:=3) hl hd hr hb a₃ c₃
    (by decide) f₃ (by decide) (by decide) (by decide) (by
      intro d w hw ha
      have := hw.size _ ha
      rw [card_sdiff_of_subset a₃,hs,c₃] at this
      exact this.trans (by decide))
  change z ≤ 17280000 at hz'
  change ∀ a ∈ S \ A₂, a ≤ 17280000 at f₂
  obtain ⟨t,A₁,ht,ht',c₁,a₁,_,p₁⟩ := h.next_cap (m:=1) (k:=11) hl hd hr hb a₂ c₂
    (by decide) f₂ (by decide) (by decide) (by decide) (by
      intro d w hw ha
      exact hw.three_length ha (by rw [card_sdiff_of_subset a₂,hs,c₂])
        (fun i hi => hf _ (mem_sdiff.mp hi).1))
  obtain ⟨m,rfl⟩ := card_eq_one.mp c₁
  rw [prod_singleton] at p₁
  have hu : distance l < ∏ a ∈ S, a := h.under
    (fun x hx => dvd_prod_of_mem (fun i => i) (hl x hx))
    (prod_pos fun a ha => (hf a ha).bot_lt)
  rw [p₄,p₃,p₂,p₁] at hu
  have he := Nat.mul_le_mul hx' (Nat.mul_le_mul hy'
    (Nat.mul_le_mul hz' (Nat.mul_le_mul ht' (hb m (a₁ (by simp))))))
  apply hd.not_ge (hu.le.trans (he.trans ?_))
  rw [←mul_assoc,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

end ZeroSpacing.Word

