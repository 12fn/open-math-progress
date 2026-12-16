import J110
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

theorem optimal : ∀ᶠ X : ℕ in atTop, ∀ M, 2^130*M ≤ order (segment X) →
    X ≤ 2^254 * factor (segment X) * (goodTotals X M).card := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (unremoved.and (Triple.order_tends.eventually (eventually_ge_atTop 640)))
  filter_upwards [slack,width_tends.eventually plenty,width_tends.eventually inner_grid,
    segment_tends.eventually Frequency.enough,
    segment_tends.eventually (Triple.order_tends.eventually rank_small),
    segment_tends.eventually (Triple.order_tends.eventually (eventually_ge_atTop (2^220))),
    eventually_ge_atTop B,eventually_gt_atTop 0,
    Triple.order_tends.eventually (eventually_ge_atTop 3200)] with X hs hl hi he hr hk hb hx ha
  intro M hm
  have hw : 0 < width X := by unfold width;positivity
  have hy : width X ≤ segment X := Nat.le_self_pow (by decide) _
  obtain ⟨N,hn,hx',hu,hd,ho⟩ := geometry hx hw hy hs.1
  obtain ⟨hm',hh'⟩ := hB N (hb.trans hn)
  have hg := grid hh' hm' (Nat.pow_le_pow_left ho 2) hd
  have ht := hi _ hl hk (Nat.log_mono_right hy) M hm
  let k := order (segment X)
  have hz : (2^(order X/160))^160 ≤ N := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ _)).trans
      ((Nat.pow_log_le_self 2 hx.ne').trans hn)
  have h : Setup N (width X) (segment X) k (2^(order X/160)) :=
    ⟨rfl,rfl,hl,hk,hs.2,hz,size_bound ha,hr⟩
  have eq : width X^3*width X = segment X := (pow_succ _ _).symm
  have h' : Setup N (width X) (width X^3*width X) k (2^(order X/160)) := by rwa [eq]
  rw [← eq]
  exact two_scales h' (by rwa [eq]) hm hn (by rwa [eq]) hg ht

end
end A239428.Thin
