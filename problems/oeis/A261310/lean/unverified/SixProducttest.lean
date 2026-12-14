import GridPeel
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem six_product (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=6)
    (hf : ∀ x ∈ S, 1<x) (hd : 2^98 < l.length+1) :
    ∃ R ∈ S, (∏ i ∈ S.erase R, i) ≤ 2^106 := by
  obtain ⟨a,A₅,_,ha,c₅,s₅,f₅,p₅⟩ := h.six_floor hl hs hf ((by decide : 8^6 ≤ 2^98).trans_lt hd)
  obtain ⟨b,A₄,_,hb,c₄,s₄,f₄,p₄⟩ := h.peel_grid (m:=4) (k:=1) hl hd s₅ c₅
    f₅ (by decide) (by decide) (by decide) (by
      intro d w hw hu
      have := hw.size _ hu
      rw [card_sdiff_of_subset s₅,hs,c₅] at this
      exact this.trans (by decide))
  change b ≤ 1800 at hb
  change ∀ z ∈ S \ A₄, z ≤ 1800 at f₄
  obtain ⟨x,A₃,_,hx,c₃,s₃,f₃,p₃⟩ := h.peel_grid (m:=3) (k:=3) hl hd s₄ c₄
    f₄ (by decide) (by decide) (by decide) (by
      intro d w hw hu
      have := hw.size _ hu
      rw [card_sdiff_of_subset s₄,hs,c₄] at this
      exact this.trans (by decide))
  change x ≤ 172800 at hx
  change ∀ z ∈ S \ A₃, z ≤ 172800 at f₃
  obtain ⟨y,A₂,_,hy,c₂,s₂,f₂,p₂⟩ := h.peel_grid (m:=2) (k:=11) hl hd s₃ c₃
    f₃ (by decide) (by decide) (by decide) (by
      intro d w hw hu
      exact hw.three_length hu (by rw [card_sdiff_of_subset s₃,hs,c₃])
        (fun i hi => hf _ (mem_sdiff.mp hi).1))
  change y ≤ 34214400 at hy
  change ∀ z ∈ S \ A₂, z ≤ 34214400 at f₂
  obtain ⟨z,A₁,_,hz,c₁,s₁,_,p₁⟩ := h.peel_grid (m:=1) (k:=708599) hl hd s₂ c₂
    f₂ (by decide) (by decide) (by decide) (by
      intro d w hw hu
      exact hw.four_length hu (by rw [card_sdiff_of_subset s₂,hs,c₂])
        (fun i hi => hf _ (mem_sdiff.mp hi).1))
  obtain ⟨R,rfl⟩ := card_eq_one.mp c₁
  have hr : R ∈ S := s₁ (by simp)
  refine ⟨R,hr,?_⟩
  have he := mul_prod_erase S (fun i => i) hr
  rw [p₅,p₄,p₃,p₂,p₁,prod_singleton] at he
  have hv : (∏ i ∈ S.erase R, i) = a*(b*(x*(y*z))) := by
    apply Nat.eq_of_mul_eq_mul_left (hf R hr).bot_lt
    exact he.trans (by ring)
  rw [hv]
  exact (Nat.mul_le_mul ha (Nat.mul_le_mul hb
    (Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)))).trans (by decide)

end ZeroSpacing.Word

