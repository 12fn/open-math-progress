import TrioGrid
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

theorem sole_peg {x y : ℕ} (h : y ∣ x) (hx : 0 < x) (hu : x < (F+1)*y) :
    x ∈ (Icc 1 F).image (y*·) := by
  obtain ⟨j,rfl⟩ := h
  rw [mul_comm] at hu
  have hj : j < F+1 := Nat.lt_of_mul_lt_mul_right hu
  exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hx,by omega⟩,rfl⟩

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem solo_peg (ht : CommonSlot t p q r) (hu : b ≤ t)
    (hi : i ∈ events b n) (hp : p ∣ g i)
    (hq : i ≤ t+(F+1)*q) (hr : i ≤ t+(G+1)*r) :
    prevJump b n i-t ∈ pegs q r F G := by
  obtain ⟨hl,hn⟩ := (mem_events.mp hi).1
  have hlt : prevJump b n i < i := (previousAt_bound _ hl).2
  by_cases he : prevJump b n i ≤ t
  · rw [Nat.sub_eq_zero_of_le he];exact mem_insert_self _ _
  obtain ⟨hc,hw⟩ := f.chain.previous_candidate hl hn.le
  have hj := hc.resolve_left (by omega)
  have ha := f.chain.neighbors_coprime hj hw
  have hm := Nat.minFac_dvd (g (prevJump b n i))
  rw [pegs,mem_insert,mem_union]
  right
  rcases f.least hj with h|h|h <;> rw [h] at hm
  · exact (f.primes.1.1.coprime_iff_not_dvd.mp (ha.of_dvd_left hp) hm).elim
  · exact .inl (sole_peg (slot_diff f.primes.2.1.2 ht.2.1 (hm.trans (Nat.gcd_dvd_right _ _))
      (by omega)) (by omega) (by omega))
  exact .inr (sole_peg (slot_diff f.primes.2.2.2 ht.2.2 (hm.trans (Nat.gcd_dvd_right _ _))
    (by omega)) (by omega) (by omega))

theorem solo_select (u : ℕ) (hn : F+G+2 ≤ p^k) :
    ∃ j < F+G+2, j ∉ shadowSlots u (p*(q^2*r^2)) p (p^k) (F+G+2) (pegs q r F G) := by
  obtain ⟨hpq,hpr,_⟩ := f.coprimes
  let E := shadowSlots u (p*(q^2*r^2)) p (p^k) (F+G+2) (pegs q r F G)
  have ha : E.card ≤ F+G+1 := (shadow_count u _ f.primes.1.1.pos
    (f.primes.1.2.mul_left (f.primes.1.2.pow_left k)) rfl
    (((hpq.pow_right 2).mul_right (hpr.pow_right 2)).pow_left k) hn).trans (peg_count ..)
  by_cases he : range (F+G+2) ⊆ E
  · have := card_le_card he
    rw [card_range] at this
    omega
  obtain ⟨j,hj,he⟩ := not_subset.mp he
  exact ⟨j,mem_range.mp hj,he⟩
end TrioCycle
end ZeroSpacing
