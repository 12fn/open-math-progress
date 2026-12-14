import StockFive
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d m R P k H N J Y n U g : ℕ} {l u : List ℕ} {A S : Finset ℕ}

theorem boundedPart.product (h : boundedPart S A n H P) (hf : ∀ x ∈ S, 1<x) :
    (∏ i ∈ S \ A, i) ≤ P := by
  have hh := h.2.2.2
  rw [←prod_sdiff h.1] at hh
  exact Nat.le_of_mul_le_mul_right hh
    (prod_pos (fun x hx => (hf _ (h.1 hx)).bot_lt))

theorem span_dichotomy (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=n+5)
    (hf : ∀ x ∈ S, 1<x) (hn : 2 ≤ n) (he : 2*S.card^2=U) :
    l.length+1 ≤ spanLimit U n ∨ distance l < (spanLimit U n)^2 := by
  by_cases hd : l.length+1 ≤ spanLimit U n
  · exact .inl hd
  obtain ⟨A,hb⟩ := h.five_part hl hs hf hn he (not_le.mp hd)
  let M := ∏ i ∈ S \ A, i
  have hh : ∀ x ∈ l, x ∣ M ∨ x ∈ A := by
    intro x hx
    by_cases h' : x ∈ A
    · exact .inr h'
    exact .inl (dvd_prod_of_mem (fun i => i) (mem_sdiff.mpr ⟨hl _ hx,h'⟩))
  have hm : 0<M := prod_pos (fun i hi => (hf _ (mem_sdiff.mp hi).1).bot_lt)
  have hu := scale_lower (S:=S) (by omega) he
  have hv : 5*U*M ≤ (wideScale U)^2 :=
    (Nat.mul_le_mul_left _ (hb.product hf)).trans (stock_scale _)
  have ha : 10*A.card^2 ≤ 5*U := by
    have := Nat.pow_le_pow_left (card_le_card hb.1) 2
    omega
  have hw := h.modulus_dichotomy hh hb.2.1 hm (fun x hx => (hf x (hb.1 hx)).bot_lt)
    ((Nat.mul_le_mul_right _ ha).trans hv) ((Nat.le_mul_of_pos_left _ (by omega)).trans hv)
  rw [←pow_mul,mul_comm 2,pow_mul] at hw
  rcases hw with ht | ht
  · exact Or.inl (Nat.le_of_pow_le_pow_left (by decide : 2 ≠ 0) ht)
  exact .inr ht

end ZeroSpacing.Word
#check Nat.le_of_pow_le_pow_left
#check prod_sdiff
#check ZeroSpacing.Cycle.size_bound
