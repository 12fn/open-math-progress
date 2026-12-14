import CapLower
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

structure ConstrainedCycle (b n : ℕ) : Prop extends TightCycle b n where
  fails_strong : ¬strongBound b n
  jumps_min : 533 ≤ K b n
  sizes_min : 7 ≤ (sizes b n).card
  sizes_grow : X b ≤ sizeCeiling (sizes b n).card
  trio_max : (bases b n).card ≤ 3 → ∀ p ∈ bases b n, p < 2^47
  trio_min : (bases b n).card ≤ 3 → 2^(114+8*tenth b) ≤ K b n
  unit_rate : ∀ u v, b < u → u ≤ v → v ≤ n →
    (∀ i, u ≤ i → i < v → 1 < g i → fixedRate b n 1 1 i) →
    20*drift u v < 19*drift (b+1) n
  high60 : K b n ≤ 2^38 → 64 ≤ (highRatio b n 60).card
  high28 : K b n ≤ 2^54 → 64 ≤ (highRatio b n 28).card
  high_short : K b n ≤ 1024 → 372 ≤ (highRatio b n 28).card
  fast_count : ∀ k s m, K b n ≤ 2^k → 10 ≤ k → 10 ≤ s → 3 ≤ m →
    2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b) → m^2 ≤ (fast b n s).card
  eight : ∀ E : Finset ℕ, E.card ≤ 8 → X b < 2^20 * kept E b n
  mass_low : 480*B b ≤ cappedMass b n (B b)
  mass_mid : 406*(256*B b) ≤ cappedMass b n (256*B b)
  mass_top : 380*(2048*B b) ≤ cappedMass b n (2048*B b)
  mass_all : ∀ w u, B b ≤ w → 3 ≤ u → 2^(5*u+1)*((12*u^2+12)*w) ≤ X b →
    u^2*w ≤ cappedMass b n w

theorem constrained_obstruction (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, ConstrainedCycle b n ∧ ¬swiftBound b n ∧ ¬softBound b n ∧
      ¬truncBound b n ∧ ¬(X n).Prime := by
  obtain ⟨b,n,hr,ha,hv,hc⟩ := tight_obstruction hb
  have h := hr.chain
  refine ⟨b,n,?_,h.no_swift hc,hv,h.no_trunc hc,hc⟩
  exact ⟨hr,ha,h.jumps533 hc,h.seven_sizes hc,h.size_ceiling hc,h.three_max hc,h.three_long hc,
    fun _ _ hu ht hn hf => (h.outside_one hc hu ht hn hf).2.2,h.sixtyfour60 hc,
    h.sixtyfour28 hc,h.ratios372 hc,fun _ _ _ => h.fast_card_sharp hc,fun _ => h.eight_mass hc,
    h.cap480 hc,h.cap406 hc,h.cap380 hc,fun _ _ => h.cap_quadratic hc⟩

theorem of_swift (hf : ∀ b n, ConstrainedCycle b n →
    swiftBound b n ∨ softBound b n ∨ truncBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,h,hr,hs,hu,_⟩ := constrained_obstruction ⟨n,hn,hz,hc⟩
  exact (hf b t h).elim hr (fun hv => hv.elim hs hu)

theorem of_constrained (hf : ∀ b n, ConstrainedCycle b n → ¬swiftBound b n →
    ¬softBound b n → ¬truncBound b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,h,hr,hs,hu,ht⟩ := constrained_obstruction ⟨n,hn,hz,hc⟩
  exact ht (hf b t h hr hs hu)
end ZeroSpacing

