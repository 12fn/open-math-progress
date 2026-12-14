import LargePrime
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def nearlyMax (b n : ℕ) := bigPrimes b n \ loose b n 1024
def correction (b m : ℕ) := 2^(Nat.log 2 (X b)/2-10*m-31)
def logScale (b : ℕ) := 7+(Nat.log 2 (X b)-222)/48

theorem Cycle.cuts_tight {b n : ℕ} (h : Cycle b n) :
    K b n+1 ≤ 65536*((loose b n 1024).card+(nearlyMax b n).card+1) := by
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
  have this : E.card ≤ (loose b n 1024).card+(nearlyMax b n).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro i hi
    simp only [E,mem_union,nearlyMax,mem_sdiff] at *
    tauto
  have := jmono (show b+1 ≤ n from h.lt)
  unfold K;omega

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem tight_count (hc : ¬(X n).Prime) (hr : RatioFour b n)
    {m : ℕ} (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 10*m+41 ≤ Nat.log 2 (X b)/2) :
    correction b m * (4*(Nat.log 2 (X b)+1)) ≤ (nearlyMax b n).card := by
  let d := Nat.log 2 (X b)/2-10*m-31
  have hd : 10 ≤ d := by unfold d;omega
  have hk := h.count_four hc hr hm hl (by unfold d;omega :
    9*m+(d+(m+4)+17)+10 ≤ Nat.log 2 (X b)/2)
  have h1 : 4*(Nat.log 2 (X b)+1) ≤ 2^(m+4) := by
    have hh : Nat.log 2 (X b)+1 ≤ 2^(m+2) := le_trans hl (cubic_ceiling hm)
    rw [show m+4=m+2+2 by omega,pow_add 2 (m+2)]
    omega
  have hv := h.loose_card hr (by decide : 0 < 1024)
  have h2 : 1024 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have h3 := hv.trans_le (Nat.mul_le_mul h2 h1)
  have hh := h.cuts_tight
  rw [pow_add 2 _ 17,pow_add 2 d] at hk
  apply le_trans (Nat.mul_le_mul_left (2^d) h1)
  omega


theorem correction_ratio (hc : ¬(X n).Prime)
    {m : ℕ} (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 10*m+41 ≤ Nat.log 2 (X b)/2) :
    correction b m ^ (nearlyMax b n).card * ((X b)^4*gapProd b n) <
      (correction b m+1)^(nearlyMax b n).card * volume b n := by
  let D := correction b m
  let M := (nearlyMax b n).card
  have hd : 0 < D := by unfold D correction; positivity
  by_cases hr : RatioFour b n
  · have hh := ratio_block hd _ (h.tight_count hc hr hm hl hj)
    have hp : (X b)^4 < 2^(4*(Nat.log 2 (X b)+1)) := by
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    have hv : gapProd b n ≤ volume b n := by simpa using h.fast_product 0
    calc
      _ = ((X b)^4*D^M)*gapProd b n := by rw [←mul_assoc,mul_comm (correction b m ^ _)]
      _ < (D+1)^M*gapProd b n := Nat.mul_lt_mul_of_pos_right
        ((Nat.mul_lt_mul_of_pos_right hp (by positivity : 0 < D^M)).trans_le hh)
        (gapProd_pos _ _)
      _ ≤ _ := Nat.mul_le_mul_left _ hv
  · exact (Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hr)
      (by positivity : 0 < D^M)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

end Cycle

def adjustedBound (b n : ℕ) :=
  (correction b (logScale b)+1)^(nearlyMax b n).card * volume b n ≤
    correction b (logScale b) ^ (nearlyMax b n).card * ((X b)^4*gapProd b n)

theorem Cycle.adjusted {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) : ¬adjustedBound b n := by
  have hh := h.log_lower hc
  exact not_le.mpr (h.correction_ratio hc (by unfold logScale; omega : 7 ≤ logScale b)
    (stretch_scale hh).1 (by unfold logScale;omega))

theorem of_adjusted (hf : ∀ b n, Restrictions b n → adjustedBound b n) :
    ∀ n, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_restrictions
  intro b n hr
  exact by_contra fun hc => hr.chain.adjusted hc (hf b n hr)

end ZeroSpacing

