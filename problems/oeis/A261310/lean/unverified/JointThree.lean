import Return
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h
theorem many_near {m j : ℕ} (hc : ¬(X n).Prime) (hr : RatioFour b n)
    (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 9*m+j+27 ≤ Nat.log 2 (X b)/2) (hmj : m+14 ≤ j) :
    2^j ≤ (nearlyMax b n).card := by
  have hk := h.count_four hc hr hm hl (by omega : 9*m+(j+17)+10 ≤ Nat.log 2 (X b)/2)
  have hv : (loose b n 1024).card < 2^j := by
    apply (h.loose_card hr (by decide : 0 < 1024)).trans_le
    have h1 : 1024*(4*(Nat.log 2 (X b)+1)) ≤ 1024*(4*2^(m+2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_trans hl (cubic_ceiling hm)))
    apply h1.trans
    rw [show 1024*(4*2^(m+2)) = 2^(m+14) by
      rw [show m+14=m+2+12 by omega,pow_add 2 (m+2) 12]; ring]
    exact Nat.pow_le_pow_right (by decide) hmj
  have hh := h.cuts_tight
  rw [pow_add 2 j 17] at hk
  omega

theorem million_near (hc : ¬(X n).Prime) (hr : RatioFour b n) :
    2097152 ≤ (nearlyMax b n).card := by
  have hl := h.log_lower hc
  let m := 7+(Nat.log 2 (X b)-222)/48
  have hm : 7 ≤ m := by unfold m;omega
  have hv := h.many_near hc hr hm (stretch_scale hl).1
    (by unfold m;omega : 9*m+(m+14)+27 ≤ Nat.log 2 (X b)/2) le_rfl
  exact le_trans (show 2097152 = (2:ℕ)^21 by decide).le
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hv)


end Cycle

structure NarrowCycle (b n : ℕ) : Prop extends Restrictions b n where
  late : 222 ≤ Nat.log 2 (X b)
  short_time : 1000*T b n < 501*X b
  small_output : 100*X n < 601*X b
  no_level : ∀ j < excessTime b n, ¬(crossLevel b j).Prime
  count' : 387 ≤ K b n
  log_count : (Nat.log 2 (X b))^2 < 196*K b n
  log_large : (K b n)^4 ≤ X b → (Nat.log 2 (X b))^2 < 729*G b n
  log_weight : (Nat.log 2 (X b))^3 < 512*bitSum b n
  min376 : K b n ≤ 1000 → 376 ≤ G b n
  min301 : K b n ≤ 10^6 → 301 ≤ G b n
  min234 : K b n ≤ 10^9 → 234 ≤ G b n
  outside327 : K b n ≤ 1000 → 327 ≤ (exceptional b n).card
  min_width : K b n ≤ 10^9 → ¬ thin b n 176
  min_width' : K b n ≤ 10^6 → ¬ thin b n 236
  drop : ∀ E, X b < 2^(5*(max E.card.sqrt 2+1)+1)*expense E b n
  volume_waits : (X b)^20 * gapProd b n < 2^K b n * volume b n
  unscaled : K b n ≤ 2^20 → (X b)^20*gapProd b n < volume b n
  long_run : RatioFour b n → PrimeStretch b n (stretchExp b)
  prime_count : RatioFour b n → 2097152 ≤ (nearlyMax b n).card
  alphabet : RatioFour b n → 2^(stretchExp b) < alphabetBound (primeEvents b n).card
  packing : ∀ M e k, 0 < e → M ≠ 0 → K b n + 1 ≤ 2^k → ∀ r,
    (2*e+1)*Nat.log 2 (X b) < (e+1)*(Nat.log 2 M+1) +
      (2*e+1)*(2*(outside b n M (2^r)).card+4*e+14+4*k+2*r)

theorem narrow_cycle {b n : ℕ} (hr : Restrictions b n) (hc : ¬(X n).Prime) :
    NarrowCycle b n := by
  have h := hr.chain
  exact ⟨hr,h.log_lower hc,h.time501 hc,h.output601 hc,fun _ hj => h.no_cross_prime hc hj,
    h.jumps387 hc,h.count_log hc,h.large_log hc,h.cubic_weight hc,h.above376 hc,
    h.above301 hc,h.above234 hc,h.incomparable327 hc,h.width177 hc,h.width237 hc,
    h.precise_drop,h.ratio_twenty hc,h.ratio_twenty' hc,h.prime_stretch hc,
    h.million_near hc,h.diverse_count hc,fun _ _ _ he hm hk => h.pack_log hc he hm hk⟩


theorem narrow_of_bad (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, NarrowCycle b n ∧ ¬adjustedBound b n ∧ ¬(X n).Prime := by
  obtain ⟨b,n,hr,hc⟩ := restrictions_of_bad hb
  exact ⟨b,n,narrow_cycle hr hc,hr.chain.adjusted hc,hc⟩

theorem of_narrow_adjusted (hf : ∀ b n, NarrowCycle b n → adjustedBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,hr,ha,_⟩ := narrow_of_bad ⟨n,hn,hz,hc⟩
  exact ha (hf b t hr)

theorem of_narrow (hf : ∀ b n, NarrowCycle b n → ¬adjustedBound b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,hr,ha,ht⟩ := narrow_of_bad ⟨n,hn,hz,hc⟩
  exact ht (hf b t hr ha)

end ZeroSpacing
