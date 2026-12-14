import BoxSaving4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
theorem strong {n m : ℕ} (h : MinimalFailure n m) :
    log m≤607/1000*log n+706 := by
  have hl := h.large
  have hm := h.least.positive
  by_cases hp : n.Prime
  · have : Fact n.Prime := ⟨hp⟩
    have hr := h.residual.prime_case hp
    obtain ⟨k,hk,ht,hg⟩ := saving (p:=n) (by omega)
    exact (log_le_log (by positivity) (by exact_mod_cast h.least.least k hk hg)).trans ht
  have ht := (Nat.pow_le_pow_left h.first 2).trans (Nat.minFac_sq_le_self (by omega) hp)
  have hv := log_le_log (by positivity : 0<(m:ℝ)^2)
    (by exact_mod_cast ht : (m:ℝ)^2≤n)
  rw [log_pow] at hv
  norm_num at hv
  linarith only [hv,log_nonneg (show 1≤(n:ℝ) by exact_mod_cast (show 1≤n by omega))]


end FourSquareRefinement.Boxes
