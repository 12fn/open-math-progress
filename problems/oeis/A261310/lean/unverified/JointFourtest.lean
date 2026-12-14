import RateReturn
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

structure TightCycle (b n : ℕ) : Prop extends NarrowCycle b n where
  fails_adjusted : ¬adjustedBound b n
  fails_rare : ¬rareBound b n
  fifty_fast : 2^38 ≤ K b n+1 ∨ 50 ≤ (highRatio b n 28).card
  length_min : 467 ≤ K b n
  large418 : K b n ≤ 1000 → 418 ≤ G b n
  large335 : K b n ≤ 10^6 → 335 ≤ G b n
  outside364 : K b n ≤ 1000 → 364 ≤ (exceptional b n).card
  three_bases : 3 ≤ (bases b n).card
  trio : (bases b n).card ≤ 3 →
    2^49 ≤ K b n ∧ (∀ p ∈ bases b n, p < 2^153) ∧
    2^(max (49+4*tenth b) (8+9*tenth b)) < (tenth b+1)*(K b n+1)
  support33 : K b n ≤ 10^6 → (∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ 100 ∧ q ∣ g i) →
    33 ≤ (bases b n).card
  soft_all : ∀ W A v, B b ≤ W → 1 ≤ A → 2^(v+13)*(A*W) ≤ X b →
    1710+150*A < sqTotal v → ¬softLimit b n W A
  span_all : ∀ D s m, spans b n (fun _ => D) → 1 ≤ D → (bases b n).card ≤ s → 1 ≤ m →
    let H := (2*s+1)*m
    (X b)^m < (48*(spanFactor s H)^2)^m*2^H*D^(m+1)

theorem tight_obstruction (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, TightCycle b n ∧ ¬strongBound b n ∧ ¬softBound b n ∧ ¬(X n).Prime := by
  obtain ⟨b,n,hr,ha,hv,hk,hc⟩ := joint_obstruction hb
  have h := hr.chain
  refine ⟨b,n,?_,h.no_strong hc,h.no_soft hc,hc⟩
  exact ⟨hr,ha,hv,hk,h.jumps467 hc,h.above418 hc,h.above335 hc,h.incomparable364 hc,
    h.support_three hc,fun hs => ⟨h.three_huge hc hs,(h.three_small hc hs).2,h.three_counts hc hs rfl⟩,
    h.support33 hc,fun _ _ _ => h.soft_impossible hc,fun _ _ _ => h.support_span hc⟩

theorem of_strong (hf : ∀ b n, TightCycle b n → strongBound b n ∨ softBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,h,hr,hs,_⟩ := tight_obstruction ⟨n,hn,hz,hc⟩
  exact (hf b t h).elim hr hs

theorem of_tight (hf : ∀ b n, TightCycle b n → ¬strongBound b n → ¬softBound b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,h,hr,hs,ht⟩ := tight_obstruction ⟨n,hn,hz,hc⟩
  exact ht (hf b t h hr hs)

end ZeroSpacing

