import NineMissed
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

def outerMass (b n : ℕ) (S : Finset ℕ) (w : ℕ) :=
  ∑ i ∈ uncovered b n S, min (g i) w

theorem covered_inter (hi : i ∈ events b n) (hu : i ∉ uncovered b n S) :
    usesPrimes (S ∩ bases b n) (g i) :=
  fun p hp hd => mem_inter.mpr ⟨covered_uses hi hu p hp hd,uses_bases hi p hp hd⟩

theorem covered_regular (hi : i ∈ events b n) (hu : i ∉ uncovered b n S)
    (hv : i ∉ high_powers b n D (S ∩ bases b n)) : i ∈ regularTimes b n D := by
  refine mem_sdiff.mpr ⟨hi,?_⟩
  intro hh
  obtain ⟨p,hp,hpi⟩ := mem_biUnion.mp hh
  have hx := (dvd_pow_self p (by omega)).trans (mem_filter.mp hpi).2
  exact hv (mem_biUnion.mpr ⟨p,covered_inter hi hu p (bases_prime hp).1 hx,hpi⟩)

theorem restricted_kinds (hd : 1 ≤ D) (hh : 1 ≤ H) (hr : D ≤ 2^H)
    (hs : S ⊆ bases b n) (hb : S.card ≤ s)
    (he : ∀ i ∈ E, i ∈ regularTimes b n D ∧ usesPrimes S (g i)) :
    (E.image g).card ≤ (2*H)^s := by
  apply vector_card (by omega : 0 < 2*H) hb (fun i p => i.factorization p)
  · intro u hu p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hv : radix 2 p ≤ 2 := Nat.log_lt_self p (by decide)
    rw [mul_comm 2]
    exact (base_small (he i hi).1 (hs h) hd hh hr).trans_le (Nat.mul_le_mul_left _ hv)
  · intro u hu v hv h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    apply same_factors (mem_sdiff.mp (he i hi).1).1 (mem_sdiff.mp (he j hj).1).1
    intro p hp
    by_cases ha : p ∈ S
    · exact h p ha
    have hz (l : ℕ) (hl : l ∈ E) : (g l).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h => ha ((he l hl).2 _ (bases_prime hp).1 h)
    exact (hz i hi).trans (hz j hj).symm

end ZeroSpacing

