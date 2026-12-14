import OuterDigits
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {m k : ℕ}

def outerHigh (b n : ℕ) (S : Finset ℕ) (w : ℕ) :=
    (uncovered b n S).filter fun i => w < g i

def innerHigh (b n : ℕ) (S : Finset ℕ) (D U : ℕ) :=
    (regularTimes b n D \ uncovered b n S).filter fun i => U < g i

theorem outer_card (hl : outerMass b n S w < m*w) :
    (outerHigh b n S w).card < m := by
  have hh : (outerHigh b n S w).card*w ≤ outerMass b n S w := by
    rw [←smul_eq_mul,←sum_const]
    apply le_trans _ (sum_le_sum_of_subset (f:=fun i => min (g i) w) (show outerHigh b n S w ⊆ uncovered b n S from filter_subset _ _))
    apply sum_le_sum
    intro i hi
    exact le_min (mem_filter.mp hi).2.le le_rfl
  exact Nat.lt_of_mul_lt_mul_right (hh.trans_lt hl)

theorem inner_card (ht : T b n ≤ D) (hd : 1 ≤ D) (hh : 1 ≤ H) (hr : D ≤ R^H)
    (ha : S.card ≤ s+1) :
    (innerHigh b n S D (D*R^s)).card ≤ H^s := by
  apply fewer_count (span_all ht) hd hh hr (inter_subset_right (s₁:=S))
    ((card_le_card inter_subset_left).trans ha)
  intro i hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  obtain ⟨hi,hu⟩ := mem_sdiff.mp hi
  exact ⟨hi,covered_inter (mem_sdiff.mp hi).1 hu,hg⟩

def outerOmit (b n : ℕ) (S : Finset ℕ) (w D U : ℕ) :=
  outerHigh b n S w ∪ high_powers b n D (S ∩ bases b n) ∪ innerHigh b n S D U

theorem outer_omit_card (hl : outerMass b n S w < m*w)
    (ht : T b n ≤ D) (hd : 1 ≤ D) (hh : 1 ≤ H) (hr : D ≤ R^H)
    (ha : S.card ≤ s+1) :
    (outerOmit b n S w D (D*R^s)).card ≤ m+s+H^s := by
  have h1 := outer_card hl
  have h2 := (high_count (S:=S ∩ bases b n) inter_subset_right ht).trans
    ((card_le_card inter_subset_left).trans ha)
  have h3 := inner_card ht hd hh hr ha
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) h3).trans
  omega

end ZeroSpacing
