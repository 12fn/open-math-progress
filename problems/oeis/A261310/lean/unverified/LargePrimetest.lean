import WeightedCore
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def bigPrimes (b n : ℕ) :=
  (events b n).filter fun i => (g i).Prime ∧ 1024 < g i

theorem Cycle.cuts1024 {b n : ℕ} (h : Cycle b n) :
    K b n+1 ≤ 65536*((loose b n 1024).card+(bigPrimes b n).card+1) := by
  let A := fun i => closePrime b n 1024 i ∧ g i ≤ 1024
  have hs : shortIndex b n A 65536 :=
    fun _ _ hu hut ht he => Cycle.bounded_close_gen (H:=1024) far_data h hu hut ht he
  let E := loose b n 1024 ∪ bigPrimes b n
  have hE : E ⊆ events b n := union_subset (filter_subset _ _) (filter_subset _ _)
  have hv := hs.bound (show b < b+1 by omega) h.lt le_rfl E
    (fun i hi => (mem_events.mp (hE hi)).1) (by
      intro i hi hit hg hn
      have hm := mem_events.mpr (show (b < i ∧ i < n) ∧ 1 < g i from ⟨⟨hi,hit⟩,hg⟩)
      have hc := h.close_prime (by decide : 10 ≤ 1024) hm (fun h => hn (mem_union_left _ h))
      exact ⟨hc,le_of_not_gt (fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hm,hc.1,h⟩)))⟩)
  have : E.card ≤ (loose b n 1024).card+(bigPrimes b n).card := card_union_le _ _
  have := jmono (show b+1 ≤ n from h.lt)
  unfold K;omega

theorem Cycle.time_four_stronger {b n m : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3) :
    X b < 2^(9*m+7) * (T b n + 1) := by
  have h1 := h.high_count hr (by omega : 0 < m) hl
  have hs := max_le (Nat.sqrt_le_sqrt h1) (show 2 ≤ (m^2).sqrt by
    exact Nat.le_sqrt'.mpr (Nat.pow_le_pow_left (by omega) _))
  rw [Nat.sqrt_eq'] at hs
  have hk := kept_waits h.lt (4*m)
  have he : expense (highRatio b n (4*m)) b n ≤ 2^(4*m+1)*(T b n+1) := by
    change 20+11*T b n+_ ≤ _
    rw [pow_succ]
    have h3 : 20 ≤ (2:ℕ)^(4*m) := le_trans (by decide : 20 ≤ (2:ℕ)^5)
      (Nat.pow_le_pow_right (by decide) (by omega))
    linarith only [hk,Nat.mul_le_mul_right (T b n) h3,h3,Nat.zero_le (T b n)]
  apply (h.precise_drop (highRatio b n (4*m))).trans_le
  apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5*(max (highRatio b n (4*m)).card.sqrt 2+1)+1 ≤ 5*(m+1)+1 by omega)) he).trans
  rw [← mul_assoc,←pow_add,show 5*(m+1)+1+(4*m+1)=9*m+7 by omega]


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem count_four {m j : ℕ} (hc : ¬(X n).Prime) (hr : RatioFour b n)
    (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 9*m+j+10 ≤ Nat.log 2 (X b)/2) : 2^j ≤ K b n+1 := by
  by_contra! hk
  have hs : 0 < B b := Nat.le_sqrt.mpr (by unfold X;omega : 1*1 ≤ 11*X b+10)
  have ht : T b n+1 ≤ 2^(j+(Nat.log 2 (X b)/2+3)) := by
    have h1 : T b n ≤ (K b n+1)*B b := h.time_bound hc
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul (by omega : K b n+1+1 ≤ 2^j) (sqrt_log_cap h.pos))
    rw [Nat.succ_mul]
    omega
  have hv := (h.time_four_stronger hr hm hl).trans_le (Nat.mul_le_mul_left _ ht)
  rw [←pow_add] at hv
  have := log_from_power (by unfold X;omega) hv
  omega

theorem many_big {m j : ℕ} (hc : ¬(X n).Prime) (hr : RatioFour b n)
    (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 9*m+j+27 ≤ Nat.log 2 (X b)/2) (hmj : m+14 ≤ j) :
    2^j ≤ (bigPrimes b n).card := by
  have hk := h.count_four hc hr hm hl (by omega : 9*m+(j+17)+10 ≤ Nat.log 2 (X b)/2)
  have hv : (loose b n 1024).card < 2^j := by
    apply (h.loose_card hr (by decide : 0 < 1024)).trans_le
    have h1 : 1024*(4*(Nat.log 2 (X b)+1)) ≤ 1024*(4*2^(m+2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_trans hl (cubic_ceiling hm)))
    apply h1.trans
    rw [show 1024*(4*2^(m+2)) = 2^(m+14) by
      rw [show m+14=m+2+12 by omega,pow_add 2 (m+2) 12]; ring]
    exact Nat.pow_le_pow_right (by decide) hmj
  have hh := h.cuts1024
  rw [pow_add 2 j 17] at hk
  omega

theorem two_million (hc : ¬(X n).Prime) (hr : RatioFour b n) :
    2097152 ≤ (bigPrimes b n).card := by
  have hl := h.log_lower hc
  let m := 7+(Nat.log 2 (X b)-222)/48
  have hm : 7 ≤ m := by unfold m;omega
  have hv := h.many_big hc hr hm (stretch_scale hl).1
    (by unfold m;omega : 9*m+(m+14)+27 ≤ Nat.log 2 (X b)/2) le_rfl
  exact le_trans (show 2097152 = (2:ℕ)^21 by decide).le
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hv)

end Cycle

end ZeroSpacing

