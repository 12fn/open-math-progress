import EarlyCutCost
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

structure CrossingPrefix (b j : ℕ) : Prop where
  later : N₂ ≤ b
  prime : (X b).Prime
  zero : a b = 0
  step : b < j
  alive : ∀ i, b < i → i ≤ j → a i ≠ 0
  hit : 1 < g j
  low : 16*eventMass b j < X b
  high : X b ≤ 16*(eventMass b j + g j)
  count : 147 ≤ K b j
  large : K b j ≤ 1000 → 139 ≤ G b j

def prefixCheap (b j : ℕ) : Prop :=
  ∃ E ⊆ events b j, CutCover b j E (B b) ∧ (∏ i ∈ E, g i) ≤ X b ^ prefixRank b

theorem ConstrainedCycle.cross_product (hr : ConstrainedCycle b n) (hc : ¬(X n).Prime) :
    ∃ j, CrossingPrefix b j ∧ j < n ∧ ¬prefixCheap b j := by
  have h := hr.chain
  obtain ⟨j,cut⟩ := h.early_exists hc
  obtain ⟨⟨hl,hv⟩,hg⟩ := mem_events.mp cut.at_event
  refine ⟨j,⟨hr.later,hr.prime,h.start,hl,fun i hi hj => h.mid i hi (hj.trans_lt hv),hg,
    cut.before,cut.after,h.early147 cut hc,h.early139 cut hc⟩,hv,?_⟩
  rintro ⟨E,hs,he,hv⟩
  exact (h.prefix_product cut hr.late hs he).not_ge hv

theorem of_prefix_cut (hf : ∀ b j, CrossingPrefix b j → prefixCheap b j) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,hr,_,_,_,hv⟩ := constrained_obstruction ⟨n,hn,hz,hc⟩
  obtain ⟨j,hj,_,hd⟩ := hr.cross_product hv
  exact hd (hf b j hj)
end ZeroSpacing

