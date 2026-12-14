import NineArithmetic
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}


def uncovered (b n : ℕ) (S : Finset ℕ) :=
  (events b n).filter fun i => ¬(g i).primeFactors ⊆ S

theorem covered_uses (hi : i ∈ events b n) (hu : i ∉ uncovered b n S) :
    usesPrimes S (g i) := by
  have hh : (g i).primeFactors ⊆ S := by
    by_contra h
    exact hu (mem_filter.mpr ⟨hi,h⟩)
  exact fun _ hp hd => hh (Nat.mem_primeFactors.mpr ⟨hp,hd,(g_positive i).ne'⟩)

namespace Cycle
variable (h : Cycle b n)
include h

theorem exceptions (hc : ¬(X n).Prime) (ha : S.card ≤ 3) (he : E ⊆ events b n)
    (hf : ∀ i ∈ events b n, i ∉ E → usesPrimes S (g i)) :
    9 ≤ E.card := by
  by_contra! hu
  let m := halfGrowth b
  have hl := h.log_lower hc
  have hb := half_root (m:=m) hl rfl
  have h₁ := h.duration_outside hc ha h.lt le_rfl (.inl rfl) he hf
  have h₂ := (Nat.mul_le_mul_right (trioTime b) (show E.card+1 ≤ 9 by omega)).trans
    (nine_duration hb)
  have ht : T b n ≤ 2^(158+m) := by unfold T;omega
  have hv : 2^(158+m) ≤ (2^(12+m/2))^14 := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hx : ∀ i ∈ events b n, i ∉ E → usesPrimes (S ∩ bases b n) (g i) := by
    intro i hi hne p hp hd
    exact mem_inter.mpr ⟨hf i hi hne p hp hd,uses_bases hi p hp hd⟩
  have hh := h.paid_drop inter_subset_right ((card_le_card inter_subset_left).trans ha)
    ht (by exact Nat.one_le_pow _ _ (by decide)) (by decide) hv (by omega : 1 ≤ 158+m) le_rfl hx
  exact hh.not_ge ((paid_base (E:=E) (by omega) m).trans (half_powers hl rfl).1)

theorem nine_missing (hc : ¬(X n).Prime) (hs : S.card ≤ 3) : 9 ≤ (uncovered b n S).card :=
  h.exceptions hc hs (filter_subset _ _) (fun _ hi hni => covered_uses hi hni)

theorem three_plus_eight (hs : S.card ≤ 3) (he : (uncovered b n S).card ≤ 8) :
    (X n).Prime := by
  by_contra hc
  have := h.nine_missing hc hs
  omega

theorem missed_duration (hc : ¬(X n).Prime) (hs : S.card ≤ 3) :
    n ≤ b+((uncovered b n S).card+1)*trioTime b :=
  h.duration_outside hc hs h.lt le_rfl (.inl rfl) (filter_subset _ _)
    (fun _ hi hni => covered_uses hi hni)

theorem missed_count (hs : S.card ≤ 3) :
    K b n < (2^152+1)*((uncovered b n S).card+1) := by
  have hh := (h.no_three_run hs).bound (show b < b+1 by omega) h.lt le_rfl
    (uncovered b n S) (fun _ hi => (mem_events.mp (mem_filter.mp hi).1).1)
    (fun _ hi hj hg hni => covered_uses (mem_events.mpr ⟨⟨hi,hj⟩,hg⟩) hni)
  have := jmono (show b+1 ≤ n from h.lt)
  unfold K
  omega

end Cycle
end ZeroSpacing
