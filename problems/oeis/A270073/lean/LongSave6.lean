import LongFinal6
namespace FourSquareRefinement.LongSum
open Finset Real Weight Transfer RationalSum
variable {p L d r N : ℕ}


theorem saving [Fact p.Prime] (ho : p%8=7) (he : 10^35≤log p) :
    ∃ m : ℕ, 0< m ∧ 4*log m+log p/10^9≤log p ∧ Good (p*m) := by
  obtain ⟨L,m,hl,h₁,hm,h₂,ht,hg⟩ := result ho he
  exact ⟨m,hm,margin hl (by decide) (Fact.out : p.Prime).pos hm h₁ h₂ ht,hg⟩

theorem prime_bound {m : ℕ} (h : MinimalFailure p m) (hp : p.Prime) (he : 10^35≤log p) :
    4*log m+log p/10^9≤log p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk,ht,hg⟩ := saving (p:=p) (by have := h.residual.prime_case hp;omega) he
  have hm := h.least.positive
  have hu := log_le_log (show 0<(m:ℝ) by positivity)
    (show (m:ℝ)≤k by exact_mod_cast h.least.least k hk hg)
  linarith

theorem fourth {m : ℕ} (h : MinimalFailure p m) (hp : p.Prime) (he : 10^35≤log p) :
    10^100*m^4<p := by
  have hm := h.least.positive
  have ht := hp.pos
  suffices 10^100*(m:ℝ)^4<p by exact_mod_cast this
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  norm_num
  linarith only [prime_bound h hp he,he,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

end FourSquareRefinement.LongSum
