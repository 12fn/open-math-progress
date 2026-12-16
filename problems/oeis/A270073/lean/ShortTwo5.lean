import ShortTriangle5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}
namespace Setup
variable (h : Setup p m a)
include h

lemma order_or (hu : Near p m a u) (hv : Near p m a v) (he : u≠v) :
    0<area u v ∨ 0<area v u := by
  rcases lt_or_gt_of_ne (h.different hu hv he) with ht|ht
  · right;unfold area at *;linarith
  exact .inl ht

lemma no_chain (hu : Near p m a u) (hv : Near p m a v) (hw : Near p m a w)
    (h₁ : 0<area u v) (h₂ : 0<area v w) : False := by
  apply h.ordered hu hv hw _ h₁ h₂
  apply pos_of_mul_pos_right _ (h.left_pos hv).le
  rw [show v.left*area u w=u.left*area v w+w.left*area u v by unfold area;ring]
  exact add_pos (mul_pos (h.left_pos hu) h₂) (mul_pos (h.left_pos hw) h₁)

lemma duplicate (hu : Near p m a u) (hv : Near p m a v) (hw : Near p m a w) :
    u=v ∨ v=w ∨ u=w := by
  by_contra! hn
  have hh := h.order_or hu hv hn.1
  have hg := h.order_or hv hw hn.2.1
  have hf := h.order_or hu hw hn.2.2
  rcases hh with h₁|h₁
  · rcases hg with h₂|h₂
    · exact h.no_chain hu hv hw h₁ h₂
    rcases hf with h₃|h₃
    · exact h.no_chain hu hw hv h₃ h₂
    exact h.no_chain hw hu hv h₃ h₁
  rcases hg with h₂|h₂
  · rcases hf with h₃|h₃
    · exact h.no_chain hv hu hw h₁ h₃
    exact h.no_chain hv hw hu h₂ h₃
  exact h.no_chain hw hv hu h₂ h₁

theorem at_most_two (S : Finset Point) (hs : ∀ v∈S, Near p m a v) : S.card≤2 := by
  classical
  by_contra! he
  obtain ⟨u,hu,v,hv,w,hw,h₁,h₂,h₃⟩ := Finset.two_lt_card.mp he
  exact (h.duplicate (hs u hu) (hs v hv) (hs w hw)).elim h₁ (fun h => h.elim h₃ h₂)

end Setup
end FourSquareRefinement.Shortest
