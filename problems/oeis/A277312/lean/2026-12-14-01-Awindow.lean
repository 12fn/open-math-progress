import Aestimate
namespace OMA.A277312
open ArithmeticFunction Finset Filter Real OMA.S_oeis_a277312

lemma lam_many {k R : ℕ} (hk : 2 < k) (ho : Odd k) (hs : Squarefree k)
    (hr : R < k.primeFactors.card) : 2^R * carmichael k < k := by
  induction R generalizing k with
  | zero => simpa using lam_lt (show 1 < k by omega)
  | succ R ih =>
    have hn : ¬ k.Prime := by
      intro hp
      rw [hp.primeFactors, card_singleton] at hr
      omega
    obtain ⟨m,q,hm,hq,hq2,rfl⟩ := factor_composite hk ho hn
    have hc := Nat.coprime_of_squarefree_mul hs
    rw [hc.primeFactors_mul,hq.primeFactors] at hr
    have hlim := card_union_le m.primeFactors {q}
    rw [card_singleton] at hlim
    have hm' := ih hm (Nat.odd_mul.mp ho).1 hs.of_mul_left (by omega)
    obtain ⟨h,_,hh,he⟩ := cofactor hm hq hq2 hc
    rw [he, pow_succ, ← mul_assoc, mul_assoc (2^R) 2 h]
    exact Nat.mul_lt_mul_of_lt_of_le ((Nat.mul_le_mul_left _ hh).trans_lt hm')
      (Nat.sub_le ..) hq.pos

/-- The remaining interval has relative length at most 2/(log p)^(1/5). -/
theorem narrow_window (B : ℕ) :
    ∃ p > B, p.Prime ∧ ∀ k < p^2, k - carmichael k = p →
      p < k ∧ (k-p:ℝ)^5 * Real.log p < (2*(p:ℝ))^5 := by
  obtain ⟨R,hR,hb,p,hp,hpr,hlog,h⟩ := ((eventually_ge_atTop 1).and
    ((level_tendsto.eventually (eventually_ge_atTop B)).and avoids_growing_factors)).exists
  have hp2 := (level_ge R).trans_lt hp
  refine ⟨p,hb.trans_lt hp,hpr,?_⟩
  intro k hk he
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hpr (by omega) hk he
  have hlt := lam_many (by omega) ho hs (h k hk he)
  have hl := two_lam_lt (by omega) ho hs hn
  have hk2 : k < 2*p := by omega
  have hc : k-p = carmichael k := by omega
  have hlt' : (k:ℝ)-p ≥ 0 := sub_nonneg.mpr (by exact_mod_cast hpk.le)
  have hu : ((k:ℝ)-p) * 2^R < 2*p := by
    rw [← Nat.cast_sub hpk.le,hc,mul_comm]
    exact_mod_cast hlt.trans hk2
  refine ⟨hpk, ?_⟩
  calc
    _ ≤ ((k:ℝ)-p)^5 * 2^(5*R) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (((k:ℝ)-p)*2^R)^5 := by rw [mul_pow,mul_comm 5 R,pow_mul]
    _ < _ := pow_lt_pow_left₀ hu (by positivity) (by decide)
#print axioms narrow_window
