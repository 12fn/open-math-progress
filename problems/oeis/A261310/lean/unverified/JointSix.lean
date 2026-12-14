import CrossProduct
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}


structure RestrictedFailure (b n : ℕ) : Prop extends ConstrainedCycle b n where
  no_swift : ¬swiftBound b n
  no_soft : ¬softBound b n
  no_trunc : ¬truncBound b n
  support_four : 4 ≤ (bases b n).card
  missed : ∀ S : Finset ℕ, S.card ≤ 3 → 9 ≤ (ZeroSpacing.uncovered b n S).card
  duration : ∀ S : Finset ℕ, S.card ≤ 3 →
    n ≤ b+((ZeroSpacing.uncovered b n S).card+1)*trioTime b
  outer : ∀ (S : Finset ℕ) (w : ℕ), S.card ≤ 3 → 0 < w →
    (logSide b)^2*w ≤ outerMass b n S w ∨
      X b < 2^(30*logSide b+104)*(outerMass b n S w+1)^2
  deleted : ∀ E : Finset ℕ, E.card ≤ 532 → B b < 24*kept E b n
  powers : 533 ≤ (powerEvents b n (thresholdPower b)).card
  cuts : ∀ (E : Finset ℕ) (M : ℕ), 2^15*M ≤ B b → CutCover b n E M → 533 ≤ E.card
  panel_limit : ∀ E : Finset ℕ, CutCover b n E (panel b (swiftCut b)) → ¬panelTest b n E
  weight : ∀ E ⊆ events b n, CutCover b n E (B b) →
    X b^(cutRank b ^ 2) < (∏ i ∈ E, g i)^2
  nines : ∀ E : Finset ℕ, CutCover b n E (B b) → E.card+1 ≤ cutScale b →
    ∃ S ⊆ E, S.card = 9 ∧ ∀ m : ℕ, 0 < m → (∀ i ∈ S, g i ∣ m) → X b < m
  first_cross : ∃ j, CrossingPrefix b j ∧ j < n ∧ ¬prefixCheap b j

theorem restricted_failure (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, RestrictedFailure b n ∧ ¬smallProduct b n ∧ ¬cheapNines b n ∧ ¬(X n).Prime := by
  obtain ⟨b,n,hr,hw,hs,ht,hc⟩ := constrained_obstruction hb
  have h := hr.chain
  refine ⟨b,n,?_,fun hp => hc (h.cheap_product hp),fun hp => hc (h.prime_nines hp),hc⟩
  exact ⟨hr,hw,hs,ht,h.four_factors hc,fun _ => h.nine_missing hc,fun _ => h.missed_duration hc,
    fun _ _ => h.outer_square hc,fun _ => h.after532 hc,h.power_mass hc,fun _ _ => h.cuts533 hc,
    fun _ => h.no_panel hc,fun _ => h.cut_cubic hc,fun _ => h.nine_needed hc,hr.cross_product hc⟩

theorem of_restricted (hf : ∀ b n, RestrictedFailure b n → ¬smallProduct b n →
    ¬cheapNines b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,hr,hp,ht,hh⟩ := restricted_failure ⟨n,hn,hz,hc⟩
  exact hh (hf b t hr hp ht)

theorem of_cut_products (hf : ∀ b n, ConstrainedCycle b n → smallProduct b n ∨
    cheapNines b n ∨ ∃ E, CutCover b n E (panel b (swiftCut b)) ∧ panelTest b n E) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_restricted
  intro b n hr hp ht
  rcases hf b n hr.toConstrainedCycle with h|h|⟨E,he,h⟩
  · exact (hp h).elim
  · exact (ht h).elim
  · exact (hr.panel_limit E he h).elim

end ZeroSpacing
