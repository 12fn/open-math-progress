import SatLow5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}
namespace Setup
variable (h : Setup p m a)
include h

theorem restriction (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v) :
    m%4=3 ∧ ∃ (f : Spin) (d : ℤ), d%2=0 ∧ d≠0 ∧ f.K=(m:ℤ)^2-d^2 ∧
      0<f.K ∧ ¬3 ∣ f.K ∧ ¬IsSquare (f.K:ZMod p) := by
  have : Fact p.Prime := ⟨h.prime⟩
  obtain ⟨w,f,d,l,he,_,hf,hk⟩ := h.double hu hv hne
  obtain ⟨hm,hd,_⟩ := opposite hf (h.exact_norm hu) h.mod4 hk
  have hp : 0<(p:ℤ) := by exact_mod_cast h.prime.pos
  have hh : Link p m m l u v w := ⟨hp,h.exact_norm hu,h.exact_norm hv,h.exact_cone hu,he⟩
  have hc : u.delta w=f.K := by simpa using hf.det
  have hb : 0<u.delta w := by rw [hc];exact hf.positive
  have hs : (m:ℤ)^2<p := by
    have h₁ : m^2≤ m^3 := Nat.pow_le_pow_right h.least.positive (by decide)
    have := h.small
    exact_mod_cast (show m^2<p by omega)
  have hn := hh.delta_nonsquare h.mod4 hb (by rw [hc,hk];nlinarith)
  rw [hc] at hn
  refine ⟨hm,f,d,hd,?_,hk,hf.positive,hf.no_three,hn⟩
  rintro rfl
  apply hn
  rw [hk]
  simpa using IsSquare.sq (m:ZMod p)

theorem unique (hr : p%40=31 ∨ p%40=39) (hl : m%4≠3 ∨ m<11)
    (hu : Near p m a u) (hv : Near p m a v) : u=v := by
  by_contra hn
  have : Fact p.Prime := ⟨h.prime⟩
  obtain ⟨hm,f,d,hd,hne,hk,hp,h₃,hs⟩ := h.restriction hu hv hn
  have h₅ : 10<f.K := lt_of_not_ge (fun ht => hs (Clifford.low_square hr hp ht))
  have h₆ := Clifford.no_thirteen f
  rcases (show m=3 ∨ m=7 by omega) with rfl|rfl
  · norm_num at hk
    nlinarith
  norm_num at hk
  have ha : -6≤d := by nlinarith
  have hb : d≤6 := by nlinarith
  interval_cases d <;> norm_num at hk <;> omega

end Setup
end FourSquareRefinement.Shortest
