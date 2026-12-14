import FourPower
import Rates
open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

def RateCover (b n : ℕ) : Prop :=
  ∃ (A : ℕ → Prop) (L N d : ℕ) (S : Finset ℕ) (w : ℕ → ℕ),
    shortRuns b n A L ∧
    (∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g i) ∧
    (∀ r ∈ S, 0 < r ∧ N*L*d ≤ r*w r) ∧
    (∀ i ∈ events b n, A (g i) ∨ ∃ r ∈ S, r ∣ g i) ∧
    0 < N ∧ 2*(∑ r ∈ S, w r) ≤ N ∧ L*(S.card+1) ≤ 158

theorem Cycle.prime_of_rate {b n : ℕ} (h : Cycle b n) (hf : RateCover b n) :
    (X n).Prime := by
  obtain ⟨A,L,N,d,S,w,h1,h2,h3,h4,h5,h6,h7⟩ := hf
  have hn := h.rate_bound h1 h2 h3 h4 h5 h6
  rw [mul_assoc] at hn
  exact prime_of_tail_bound h (by omega)

structure Restrictions (b n : ℕ) : Prop where
  later : N₂ ≤ b
  chain : Cycle b n
  prime : (X b).Prime
  count : 316 ≤ K b n
  huge : 10^9 < K b n ∨ 151 ≤ G b n
  width : K b n ≤ 10^9 → ¬ thin b n 67
  width' : K b n ≤ 10^6 → ¬ thin b n 77
  factor : ∃ i ∈ events b n, ∃ p, 17 ≤ p ∧ p.Prime ∧ p ∣ g i
  heavy : ∀ t, 0 < t → (2^140)^t*cost b n ≤ X b → t*330 < G b n
  support : ∀ d, spans b n d →
    X b ≤ 2^(singled b n d).card *
      (10+22*B b+18*((singled b n d).card+1)*periodMass (bases b n) d)
  retained : ∀ E : Finset ℕ, X b < 65536^(10*(E.card.sqrt+1))*((11*E.card+31)*B b+12*kept E b n)
  uncovered : ¬ RateCover b n
  history : History (X b) (X n) 0 (K b n)
  crossing : Touches (X n) 0

theorem restrictions_of_bad (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬ (X n).Prime) :
    ∃ b n, Restrictions b n ∧ ¬ (X n).Prime := by
  obtain ⟨b,n,_,h,hp,hc,hk,hg,hh,ht,_⟩ := obstruction hb
  refine ⟨b,n,⟨h.starts_after hc,h,hp,hk,hg,fun hl hw => hc (h.prime_of_thin hl hw),?_,
    h.prime_large_factor hc,fun _ ht hw => h.at_scale ht hw,
    fun _ _ => h.support_mass hc,h.drop_necessary hc,
    fun hf => hc (h.prime_of_rate hf),hh,ht⟩,hc⟩
  intro hl hw
  obtain ⟨S,hs,hi,hcard⟩ := h.width78 hc hl
  exact not_le_of_gt hcard (hw S hs hi)

theorem of_restrictions (h : ∀ b n, Restrictions b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,hr,ht⟩ := restrictions_of_bad ⟨n,hn,hz,hc⟩
  exact ht (h b t hr)

end ZeroSpacing

