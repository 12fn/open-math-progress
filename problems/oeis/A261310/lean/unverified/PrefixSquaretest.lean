import PrefixTop
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {E : Finset ℕ} {N T : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem prefix_square (hT : T ≤ n) (hc : 2*21^N * expense E b T ≤ 20^N * X b)
    (hN : 160 ≤ N) (hlevel : 42 ≤ d)
    (hass : 2342*(20^d*(21^23*X b)) <
      966*21^d * (20^23 * ∑ w ∈ bucket E (b+1) T, g w)) :
    N^2 ≤ (23+d)^2+115*d*E.card := by
  have hm : Fine.estimate 42 60 0 * (20^d*(21^23*X b)) <
      966*21^d * ∑ w ∈ bucket E (b+1) T, 20^23*g w := by
    rwa [Fine.estimate_root,← mul_sum]
  obtain ⟨t,k,hk,ht⟩ := Fine.pivot_count hm
  let z := d+t
  have hz : 42 ≤ z := by unfold z; omega
  let S := Fine.level (21^23*X b) z (fun i => 20^23*g i) (bucket E (b+1) T)
  have hs (u : ℕ) (hu : u ∈ S) : b < u ∧ u < T ∧ Fine.eligible E b z u := by
    obtain ⟨hp,hg⟩ := mem_filter.mp hu
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
    exact ⟨h1,h2,h3,hg⟩
  have hg : ∀ u ∈ S, ∀ v ∈ S, u < v →
      N^2 ≤ (z+z)^2+5*betweenCount E u v*z*z := by
    intro u hu v hv huv
    obtain ⟨h1,h2,h3⟩ := hs u hu
    obtain ⟨h4,h5,h6⟩ := hs v hv
    exact h.prefix_inner hc hN (by omega) hz h1.le huv (h5.trans_le hT) h5.le (Or.inr h3) h6
  obtain ⟨u,hu,v,hv,huv,hd⟩ := middle_spread (S:=S) hk (fun i hi => (hs i hi).2.2.coarse) hg
  obtain ⟨h1,h2,h3⟩ := hs u hu
  have hl := h.prefix_inner hc hN (le_refl 23) hz le_rfl h1 (h2.trans_le hT) h2.le (Or.inl rfl) h3
  have hp := top_flexible hlevel ht hl hd
  have := mono_ignored E huv
  have : ignored E v ≤ E.card := card_filter_le _ _
  apply hp.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  unfold betweenCount
  omega

theorem early_square (cut : EarlyCut b n j) (hc : 2*21^N*expense E b j ≤ 20^N*X b)
    (hN : 160 ≤ N) : N^2 ≤ 18496+12995*E.card := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp cut.at_event
  have hg := h.bucket_grow E (u:=b+1) (by omega) hl hr.le
  have he : H (b+1) = 10 := by rw [H,reset h.pos h.start];unfold X;omega
  have hh := (h.event_height cut.at_event).1
  have ht := (h.hstep hl hr).2
  have hp := cut.after
  have hx : X b ≤ 32*(expense E b j+∑ i ∈ bucket E (b+1) j, g i) := by
    unfold expense;omega
  have hd := Fine.ratio_small hc hN
  apply h.prefix_square hr.le hc hN (by decide : 42 ≤ 113)
  have hv : 0 < X b := by unfold X;omega
  linarith only [hd,hx,hv]

end Cycle
end ZeroSpacing

