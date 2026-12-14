import SatMove5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}
namespace Setup
variable (h : Setup p m a)
include h

lemma positive_sat (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v)
    (hr : ray p a w) {c : ℤ} (hc : 0<c) (he : u.comb v i j=w.comb w c 0) :
    c ∣ i ∧ c ∣ j := by
  have ht := move he (-(i/c)) (-(j/c)) 1
  rw [mul_neg,mul_neg,one_mul,one_mul,add_comm,← sub_eq_add_neg,
    ← Int.emod_def,add_comm _ j,← sub_eq_add_neg,← Int.emod_def] at ht
  have hh := h.mod_zero hu hv hne
    (ray_turn (ray_turn hu.line hv.line _ _) hr 1 1) hc ht
    (Int.emod_nonneg _ hc.ne') (Int.emod_nonneg _ hc.ne')
    (Int.emod_lt_of_pos _ hc) (Int.emod_lt_of_pos _ hc)
  exact ⟨Int.dvd_of_emod_eq_zero hh.1,Int.dvd_of_emod_eq_zero hh.2⟩

theorem saturated (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v)
    (hr : ray p a w) {c : ℤ} (hc : c≠0) (he : u.comb v i j=w.comb w c 0) :
    c ∣ i ∧ c ∣ j := by
  rcases lt_or_gt_of_ne hc with ht|ht
  ·
    have he'' : u.comb v (-i) (-j)=w.comb w (-c) 0 := by
      have hn := congrArg (fun a : Point => a.comb a (-1) 0) he
      simpa [comb,Point.mk.injEq,neg_add,add_comm] using hn
    simpa using h.positive_sat hu hv hne hr (by omega : 0< -c) he''
  exact h.positive_sat hu hv hne hr ht he

end Setup
end FourSquareRefinement.Shortest
