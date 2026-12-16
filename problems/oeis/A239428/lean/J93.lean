import J92
namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

theorem general :
    ∀ᶠ X : ℕ in atTop, ∀ H J M, 0 < M → (order X+1)^2 ≤ H →
      5*(J*H) ≤ X → (H*M)^2 ≤ J*H →
      X ≤ 2^126*ratio (J*H)*(goodTotals X M).card := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (unremoved.and (Triple.order_tends.eventually (eventually_ge_atTop 640)))
  have hd : ∀ᶠ Y in atTop, 4 ≤ rank (order Y) := by
    filter_upwards [(Triple.order_tends.comp Triple.order_tends).eventually
      (eventually_ge_atTop 4)] with Y h
    exact h.trans (Nat.le_succ _)
  obtain ⟨C,hC⟩ := eventually_atTop.mp ((Triple.order_tends.eventually rank_small).and
    (Frequency.enough.and hd))
  filter_upwards [eventually_ge_atTop B,Triple.order_tends.eventually (eventually_ge_atTop C),
    eventually_gt_atTop 0] with X hx hX hX'
  intro H J M hm hh hu ht
  have h₀ : order X+1 ≤ H := (Nat.le_self_pow (by decide) _).trans hh
  have hp : 0 < H := by omega
  have hy : H ≤ J*H := (Nat.le_mul_of_pos_right H hm).trans
    ((Nat.le_self_pow (by decide) _).trans ht)
  have hJ : 0 < J := Nat.pos_of_mul_pos_right (hp.trans_le hy)
  obtain ⟨hk,he,hs⟩ := hC (J*H) (by omega)
  obtain ⟨N,hn,hx',hu',hd',ho⟩ := geometry hX' hp hy hu
  obtain ⟨hm',hh'⟩ := hB N (hx.trans hn)
  have hc := grid hh' hm' ((Nat.pow_le_pow_left ho 2).trans hh) hd'
  exact global_count hJ hp hu' hk he hn hx' (pay (by positivity) hk hs hm ht) hc

def reach (X M : ℕ) := ((order X+1)^2*M)^2

theorem at_reach :
    ∀ᶠ X : ℕ in atTop, ∀ M > 0, 5*reach X M ≤ X →
      X ≤ 2^126*ratio (reach X M)*(goodTotals X M).card := by
  filter_upwards [general] with X h
  intro M hm hu
  let H := (order X+1)^2
  have he : reach X M = (H*M^2)*H := by unfold H reach;ring
  rw [he] at hu ⊢
  exact h H (H*M^2) M hm le_rfl hu (by exact he.le)

end
end A239428.Asymmetric
