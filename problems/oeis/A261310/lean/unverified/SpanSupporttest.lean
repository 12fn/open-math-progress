import Support4
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

variable {b n D w : ℕ}

theorem occurrences_span (hs : spans b n (fun _ => D)) {p : ℕ} (hp : p ∈ bases b n) :
    ((events b n).filter fun i => p ∣ g i).card ≤ D+1 := by
  let S := (events b n).filter fun i => p ∣ g i
  change S.card ≤ D+1
  rcases S.eq_empty_or_nonempty with he|hn
  · rw [he,card_empty];omega
  let j := S.min' hn
  obtain ⟨hj,hg⟩ := mem_filter.mp (S.min'_mem hn)
  have hh : S ⊆ Icc j (j+D) := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨S.min'_le i hi,hs _ hp _ hj i ha hg hb⟩
  exact (card_le_card hh).trans (by rw [Nat.card_Icc];omega)

theorem count_by_span (hl : b < n) (hs : spans b n (fun _ => D)) :
    K b n ≤ (bases b n).card*(D+1) := by
  let f := fun p => (events b n).filter fun i => p ∣ g i
  have hh : events b n ⊆ (bases b n).biUnion f := by
    intro i hi
    have hp := Nat.minFac_prime (mem_events.mp hi).2.ne'
    have hd := Nat.minFac_dvd (g i)
    have hu : (g i).minFac ∈ bases b n :=
      mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr ⟨hp,hd,(g_positive i).ne'⟩⟩
    exact mem_biUnion.mpr ⟨_,hu,mem_filter.mpr ⟨hi,hd⟩⟩
  rw [←card_events hl]
  have hv := sum_le_sum (s:=bases b n) (fun p hp => occurrences_span hs hp)
  rw [sum_const,smul_eq_mul] at hv
  exact (card_le_card hh).trans (card_biUnion_le.trans hv)

theorem exponent_cover :
    w^2*(w*(w+1))+(w^2-1)*w^2 ≤ (w+1)*(w^2*(2*w)) := by
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right (w^2) (Nat.sub_le _ _)) _).trans
  linarith only [Nat.zero_le (w^3)]


theorem span_size (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hw : 1 ≤ w) (hb : (bases b n).card ≤ w^2) :
    (aboveSize b n (D^(w+1))).card < w^2+w^2 := by
  apply span_bound hs hd hb (by positivity : 0 < w^2) hw
  rw [←pow_mul]
  exact Nat.pow_le_pow_right hd exponent_cover

theorem count_pow_span (hl : b < n) (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hb : (bases b n).card ≤ w^2) : K b n ≤ 2^(2*w+1)*D := by
  have hp : w^2 ≤ 2^(2*w) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  rw [pow_succ,mul_assoc]
  exact (count_by_span hl hs).trans (Nat.mul_le_mul (hb.trans hp) (by omega))

namespace Cycle
variable (h : Cycle b n)
include h

theorem span_drop (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hw : 1 ≤ w) (hb : (bases b n).card ≤ w^2) :
    X b < 2^(10*w+6) * (20+11*T b n+K b n*D^(w+1)) := by
  let F := aboveSize b n (D^(w+1))
  have hf : F.card.sqrt ≤ 2*w := by
    have ht : F.card ≤ (2*w)^2 := by
      have := span_size hs hd hw hb
      unfold F
      nlinarith only [this,Nat.zero_le (w^2)]
    exact (Nat.sqrt_le_sqrt ht).trans_eq (Nat.sqrt_eq' _)
  apply (h.precise_drop F).trans_le
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.add_le_add_left (above_kept h.lt) _)

end Cycle
end ZeroSpacing

