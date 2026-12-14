import StockScale
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d m R P k H N J Y n U g : ℕ} {l u : List ℕ} {A S : Finset ℕ}

theorem scale_lower (hs : 7 ≤ S.card) (he : 2*S.card^2=U) : 98 ≤ U :=
  (by decide : 98 ≤ 2*7^2).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)).trans he.le)

set_option maxHeartbeats 600000 in
theorem five_part (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=n+5)
    (hf : ∀ x ∈ S, 1<x) (hn : 2 ≤ n) (he : 2*S.card^2=U)
    (hd : spanLimit U n < l.length+1) :
    ∃ A, boundedPart S A n (708599*33*U^5)
      (U * U^2 * (3*U^3) * (33*U^4) * (708599*33*U^5)) := by
  have hu := scale_lower (S:=S) (by omega) he
  have hg := guard_high hu
  have hw := wide_high hu
  have ha : 10*S.card^2=5*U := by omega
  have hv : S.card*S.card ≤ U := by rw [sq] at he;omega
  have hc : S.card+2 ≤ guardScale U := by
    have hv' := (Nat.le_mul_of_pos_right _ (by omega : 0 < S.card)).trans hv
    have := guard_one hu
    have := Nat.le_mul_of_pos_right (5*U) (by omega : 0 < 1*U)
    omega
  obtain ⟨A₁,h₁⟩ := h.start_part (n:=n+4) hl hf (by omega) hv
    (((Nat.pow_le_pow_left hc _).trans (guard_below hu hn hs.le)).trans_lt hd)
  obtain ⟨A₂,h₂⟩ := h.grow_part (m:=n+3) (k:=1) (Y:=U^2) hl hd h₁ (by decide) (by omega)
    (guard_below hu hn (by omega)) (by rw [ha];exact guard_one hu) (by omega)
    (by rw [he];exact le_of_eq (by ring)) (by
      intro d w hw ha
      have := hw.size _ ha
      rw [card_sdiff_of_subset h₁.1,h₁.2.1,hs,show n+5-(n+4)=1 by omega] at this
      exact this.trans (by decide))
  obtain ⟨A₃,h₃⟩ := h.grow_part (m:=n+2) (k:=3) (Y:=3*U^3) hl hd h₂ (by decide) (by positivity)
    (guard_below hu hn (by omega)) (by rw [ha];exact guard_two hu) (by omega)
    (by rw [he];exact le_of_eq (by ring)) (by
      intro d w hw ha
      have := hw.size _ ha
      rw [card_sdiff_of_subset h₂.1,h₂.2.1,hs,show n+5-(n+3)=2 by omega] at this
      exact this.trans (by decide))
  obtain ⟨A₄,h₄⟩ := h.grow_part (m:=n+1) (k:=11) (Y:=33*U^4) hl hd h₃ (by decide) (by positivity)
    (wide_below hu hn (by omega)) (by rw [ha];exact wide_three hu) (by omega)
    (by rw [he];exact le_of_eq (by ring)) (by
      intro d w hw ha
      exact hw.three_length ha (by rw [card_sdiff_of_subset h₃.1,h₃.2.1,hs];omega)
        (fun i hi => hf _ (mem_sdiff.mp hi).1))
  exact h.grow_part (m:=n) (k:=708599) hl hd h₄ (by decide) (by positivity)
    (wide_below hu hn (by omega)) (by rw [ha];exact wide_four hu) (by omega)
    (by rw [he];exact le_of_eq (by ring)) (by
      intro d w hw ha
      exact hw.four_length ha (by rw [card_sdiff_of_subset h₄.1,h₄.2.1,hs];omega)
        (fun i hi => hf _ (mem_sdiff.mp hi).1))

end ZeroSpacing.Word

