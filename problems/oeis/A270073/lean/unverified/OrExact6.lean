import OrGcd6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

open Cornacchia
variable {A B C d e h m : ℤ}

variable {N₀ M : ℕ}

theorem least_score (hm : LeastMultiplier N₀ M) (hs : Squarefree N₀) (hc : N₀.Coprime M) :
    Score N₀ M := by
  have ht := hm.positive
  have hn : 0<N₀ := Nat.pos_of_ne_zero hs.ne_zero
  obtain ⟨f,hf,w,hw,hx,he⟩ := tightOfGood (mul_pos hn ht) hm.rep
  rw [Nat.cast_mul] at he
  refine ⟨f,hf,fun u v hv => ?_⟩
  obtain ⟨d,e,h,hl,hr⟩ := value_le hn ht (Kpos hf.pos) hv hw hx he
    (least_primitive hm hs hc (cone hw.choose_spec) hx he)
  obtain ⟨ha,hb⟩ := value_good (Kpos hf.pos) hv hl
  have := hm.least _ ha hb
  exact ⟨d,e,h,hl,by omega⟩

theorem exact_iff (hs : Squarefree N₀) : Good N₀ ↔ Score N₀ 1 := by
  constructor
  · intro hg
    have hm : LeastMultiplier N₀ 1 := ⟨by decide,by simpa,fun _ ha _ => ha⟩
    exact least_score hm hs (Nat.coprime_one_right _)
  intro h
  simpa using h.good

theorem failure (h : MinimalFailure N₀ M) :
    ¬Score N₀ 1 ∧ (Score N₀ M ∨ M=N₀.minFac) ∧
    (∀ f : Spin, 0<f.K → Loc N₀ f.K → (M:ℤ)≤f.K) := by
  have hs := h.residual.sf
  refine ⟨(exact_iff hs).not.mp h.failure,?_,fun _ hk ht =>
    bound h.least (Nat.pos_of_ne_zero hs.ne_zero) hk ht⟩
  rcases h.coprime with hc|hc
  · exact .inl (least_score h.least hs hc)
  exact .inr hc.1
end FourSquareRefinement.Oriented
