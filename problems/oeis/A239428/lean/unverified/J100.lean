import J99
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

theorem Setup.dropped (h : Setup N H Y k Z) (g : Moment.Gate A N Z v)
    (hv : v ≤ 3*k^3) :
    (losers A (blocked Y) (allowance H k)).card*H*k^5 ≤ 2^100*N := by
  obtain ⟨hk,hu,_,_,_⟩ := h.basic
  have hp : 0 < H := hk.trans hu
  have hb := blocked_size (Y:=Y) (by rw [h.level];exact h.rank)
  rw [h.level] at hb
  replace hb := hb.trans (Nat.mul_le_mul_left 3 h.wide.le)
  have hc : A.card ≤ 2*N := by
    have := card_le_card (g.small.trans (show good N (2*N) ⊆ Ioc N (2*N) from filter_subset ..))
    rw [Nat.card_Ioc] at this
    omega
  let D := allowance H k
  let T := (losers A (blocked Y) D).card
  have hd : H^3 ≤ (D+1)*k^7 := by
    have ht : H^3 < D*k^7 := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul];omega
  have hm : T*(D+1) ≤ 2*N+2*∑ d ∈ blocked Y, (Moment.rows A d).card :=
    (losers_bound A (by simp [blocked,Collision.bad]) D).trans (Nat.add_le_add_right hc _)
  have hh : T*(D+1)*H^2 ≤ 14*k^3*N*H^2+2^95*(blocked Y).card*N*k^4 := by
    linarith only [Nat.mul_le_mul_right (H^2) hm,h.pairs g hv,
      Nat.mul_le_mul_right (N*H^2) (show 1 ≤ k^3 by exact Nat.one_le_pow _ _ hk)]
  have hq : k^15 ≤ H^2 :=
    ((Nat.pow_le_pow_right hk (by decide : 15 ≤ 20)).trans h.ample).trans
      (Nat.le_self_pow (by decide) _)
  apply le_of_mul_le_mul_right _ (show 0 < H^4*k^4 by positivity)
  change T*H*k^5*(H^4*k^4) ≤ _
  linarith only [Nat.mul_le_mul_left (T*H^2*k^9) hd,
    Nat.mul_le_mul_right (k^16) hh,Nat.mul_le_mul_right (N*k^4) hb,
    Nat.mul_le_mul_right (H^2*N*k^4) hq,Nat.zero_le (N*H^4*k^4)]

end
end A239428.Thin
