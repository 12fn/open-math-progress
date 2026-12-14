import SatEnergy5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}
namespace Setup
variable (h : Setup p m a)
include h

lemma no_short (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v)
    (hr : ray p a w) {c : ℤ} (hc : 0<c) (he : u.comb v i j=w.comb w c 0)
    (hi : 0≤ i) (hj : 0≤j) (hi' : i<c) (hj' : j<c)
    (hg : 0< i+j) (hs : i+j≤c) : False := by
  have hq := unscale_cone (h.exact_cone hu) (h.exact_cone hv) (h.pair hu hv) hc he
  have ht := h.scaled hu hv hr hq hc he hi hj hg
  have hm : 0<(p:ℤ)*m := by rw [← h.exact_norm hu];exact hu.pos
  exact ht.not_gt (low_energy hm (h.range_norm hu hv hne).2 hi hj hi' hj' hs)

lemma mod_zero (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v)
    (hr : ray p a w) {c : ℤ} (hc : 0<c) (he : u.comb v i j=w.comb w c 0)
    (hi : 0≤ i) (hj : 0≤j) (hi' : i<c) (hj' : j<c) :
    i=0 ∧ j=0 := by
  by_contra! hn
  rcases le_or_gt (i+j) c with hh|hh
  · exact h.no_short hu hv hne hr hc he hi hj hi' hj' (by omega) hh
  have ht := move he 1 1 (-1)
  rw [show c*1+ -1*i=c-i by ring,show c*1+ -1*j=c-j by ring] at ht
  exact h.no_short hu hv hne (ray_turn (ray_turn hu.line hv.line 1 1) hr 1 (-1)) hc ht
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end Setup
end FourSquareRefinement.Shortest
