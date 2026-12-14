import PassageBound
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {k U S G : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem turn_cubic (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n)
    (hneq : turnLeft i j k ≠ turnRight i j k)
    (hu : hQuot i+1 ≤ U) (hv : hQuot j+1 ≤ U) (hw : hQuot k ≤ U)
    (hl : G ≤ g i) (hm : G ≤ g j) (hr : G ≤ g k)
    (hs : hSlack i j ≤ S) (ht : hSlack j k ≤ S) :
    G ≤ 2*U^3*S^2 ∨ G^3 ≤ 4*S^3*U*X j := by
  have hx := hm.trans (h.turn_diff hi hij hjk hn hneq hu hv hw hs ht)
  have hy := h.turn_scaled hi hij hjk hn hl hm hr hs ht
  by_cases hc : G ≤ 2*U^3*S^2
  · exact .inl hc
  right
  linarith only [Nat.mul_le_mul_left (G^2) hx,Nat.mul_le_mul_left (G^2) (not_le.mp hc).le,
    Nat.mul_le_mul_left (S^2*U) hy]

theorem forced_balance (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n)
    (hu : hQuot i+1 ≤ U) (hv : hQuot j+1 ≤ U) (hw : hQuot k ≤ U)
    (hl : G ≤ g i) (hm : G ≤ g j) (hr : G ≤ g k)
    (hs : hSlack i j ≤ S) (ht : hSlack j k ≤ S)
    (h1 : 2*U^3*S^2 < G) (h2 : 48*S^3*U*X b < G^3) :
    turnLeft i j k = turnRight i j k ∧ ¬turnSign i j k := by
  have he : turnLeft i j k = turnRight i j k := by
    by_contra hn'
    have hp := (h.turn_cubic hi hij hjk hn hn' hu hv hw hl hm hr hs ht).resolve_left h1.not_ge
    have hx := (h.size (hi.trans hij) (hjk.trans hn).le).2
    linarith only [hp,h2,Nat.mul_le_mul_left (4*S^3*U) hx]
  refine ⟨he,fun hs' => ?_⟩
  have := h.turn_bound hi hij hjk hn hs'
  have := g_positive j
  omega

theorem neighbor_increase (hi : b < i) (hnear : Nearest b n i j k)
    (hu : hQuot i+1 ≤ 2^12) (hv : hQuot j+1 ≤ 2^12) (hw : hQuot k ≤ 2^12)
    (hl : G ≤ g i) (hm : G ≤ g j) (hr : G ≤ g k)
    (hs : j-i ≤ 372) (ht : k-j ≤ 372)
    (h1 : 2^61 < G) (h2 : 2^54*X b < G^3) :
    j-i < k-j ∧ 11*(j-i) ≤ hQuot j := by
  obtain ⟨_,hij,hjk,hn⟩ := hnear.indices
  have h₁ := h.neighbor_slack hi hnear.mid hnear.first
  have h₂ := h.neighbor_slack (hi.trans hij) hnear.last hnear.later
  have he := (h.forced_balance (S:=2^12) hi hij hjk hn hu hv hw hl hm hr
    (by omega) (by omega) (by omega) (by omega)).2
  have hx : ¬(k-j ≤ j-i ∨ hQuot j ≤ hSlack i j) := fun hh => he (h.neighbor_sign hi hnear hh)
  omega

end Cycle
end ZeroSpacing

