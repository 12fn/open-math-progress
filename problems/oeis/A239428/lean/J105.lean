import J104
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

variable {f : ℕ → ℕ}

theorem cost_kept (h : Setup N H (J*H) k Z)
    (he : J*H ≤ 8*(order (J*H))^2*(enters (J*H)).card)
    (hf : Select f H N) (hm : M ≤ k)
    (hn : X ≤ N) (hx : 2*N+3*(J*H) ≤ 3*X) :
    2^130*(kept f N H (J*H) k).card*H ≤
      3*N + 2^132*factor (J*H)*(goodTotals X M).card := by
  have hp := h.basic
  have hy : 0 < J*H := by omega
  have hj := Nat.pos_of_mul_pos_right hy
  have ht := sum_le_sum (s:=groups N (J*H)) fun q _ => local_bound h he hf q M
  rw [← sum_mul,← piece_sum hf (by have := h.hi;omega) hj (by omega),sum_add_distrib,sum_const,
    smul_eq_mul,← mul_sum] at ht
  have hw := Nat.mul_le_mul_left (factor (J*H)) (sum_hits (M:=M) hy hn hx)
  have hg := group_count (show J*H ≤ N by omega)
  have ha := Nat.mul_le_mul_left (groups N (J*H)).card (h.afford hm)
  linarith only [ht,hw,hg,ha]

theorem cases_grid (h : Setup N H (J*H) k Z)
    (he : J*H ≤ 8*(order (J*H))^2*(enters (J*H)).card)
    (hf : Select f H N) (hm : M ≤ k)
    (hn : X ≤ N) (hx : 2*N+3*(J*H) ≤ 3*X)
    (hc : 2*N ≤ 2^124*(H*(cells N H 0).card)) :
    X ≤ 2^132*factor (J*H)*(goodTotals X M).card ∨
    N ≤ 2^124*H*(tall f N H k).card := by
  have hw := h.waste_cost
  have ha := cost_kept h he hf hm hn hx
  by_cases ht : N ≤ 2^124*H*(tall f N H k).card
  · exact Or.inr ht
  left
  linarith only [ht,hn,ha,hw,hc,Nat.mul_le_mul_right H (split_grid hf (J*H) k)]

end
end A239428.Thin
