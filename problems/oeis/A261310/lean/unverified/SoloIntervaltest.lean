import SoloShift
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem solo (hn : F+G+2 ≤ p^k) (hn' : F+G+2 ≤ 2^18)
    (hq : D ≤ (F+1)*q) (hr : D ≤ (G+1)*r) (hd : D < q^2) :
    ∃ t, ChosenSlot b n t p q r (p^k) D ∧ b+r ≤ t ∧ t+r ≤ prevJump b n n := by
  obtain ⟨⟨hp,hp'⟩,⟨hq1,hq'⟩,hr1,hr'⟩ := f.primes
  let M := p*(q^2*r^2)
  obtain ⟨u,hu,hu',hdv⟩ := X_root (b+r)
    (Nat.mul_pos hp.pos (Nat.mul_pos (pow_pos hq1.pos 2) (pow_pos hr1.pos 2)))
    (hp'.mul_left ((hq'.pow_left 2).mul_left (hr'.pow_left 2)))
  obtain ⟨j,hj,he⟩ := f.solo_select u hn
  let t := u+M*j
  have ht : M ∣ X t := X_add_multiple hdv j
  have h0 : b+r ≤ t := hu.trans (Nat.le_add_right ..)
  have hq2 : q^2 ∣ X t := (dvd_mul_of_dvd_right (dvd_mul_right _ _) p).trans ht
  have hr2 : r^2 ∣ X t := (dvd_mul_of_dvd_right (dvd_mul_left _ _) p).trans ht
  have hs : CommonSlot t p q r := ⟨(dvd_mul_right _ _).trans ht,
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hq2,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans hr2⟩
  obtain ⟨hp0,hq0,hr0⟩ := f.compact
  have hv : M*(F+G+2) ≤ 2^160 := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul hp0.le (Nat.mul_le_mul
      (Nat.pow_le_pow_left hq0.le 2) (Nat.pow_le_pow_left hr0.le 2))) hn').trans (by decide)
  have htime : t+D < prevJump b n n ∧ t+r ≤ prevJump b n n := by
    have hh := Nat.mul_le_mul_left M hj
    rw [Nat.mul_succ] at hh
    have := f.duration
    have := Nat.pow_le_pow_left hq0.le 2
    change u < b+r+M at hu'
    unfold t
    omega
  refine ⟨t,⟨by omega,htime.1,hs,?_,?_,?_⟩,h0,htime.2⟩
  · intro i hi hi' hi'' ha
    have hl := (dvd_mul_right _ _).trans ha
    have hw := f.solo_peg hs (by omega) hi hl (by omega : i ≤ t+(F+1)*q) (by omega : i ≤ t+(G+1)*r)
    apply he
    refine mem_filter.mpr ⟨mem_range.mpr hj,_,hw,?_⟩
    change p*p^k ∣ X (t+_)
    rw [f.peg_position hs hi hi' hl]
    exact ha.trans (Nat.gcd_dvd_right _ _)
  · intro i hi hi' ha
    have := slot_separation hi (hq'.pow_left 2) hq2 ha
    omega
  intro i hi hi' ha
  have := slot_separation hi (hr'.pow_left 2) hr2 ha
  have := Nat.pow_le_pow_left f.qr.le 2
  omega

theorem no_mix_start (ht : CommonSlot t p q r) (hu : b ≤ t) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i < t+r) (hp : p ∣ g i) (hq : q ∣ g i) : False := by
  obtain ⟨hl,hn⟩ := (mem_events.mp hi).1
  have hj := slot_separation h1 f.primes.2.1.2 ht.2.1 (hq.trans (size_X i))
  have hm := (f.chain.wait_minFac hi).trans (Nat.minFac_le_of_dvd f.primes.1.1.one_lt hp)
  change i-prevJump b n i ≤ p at hm
  have hv : prevJump b n i < i := (previousAt_bound _ hl).2
  have := f.pq
  obtain ⟨ha,hb⟩ := f.chain.previous_candidate hl hn.le
  have he := ha.resolve_left (by omega)
  have hw := f.chain.neighbors_coprime he hb
  have hd := Nat.minFac_dvd (g (prevJump b n i))
  rcases f.least he with h|h|h <;> rw [h] at hd
  · exact f.primes.1.1.coprime_iff_not_dvd.mp (hw.of_dvd_left hp) hd
  · exact f.primes.2.1.1.coprime_iff_not_dvd.mp (hw.of_dvd_left hq) hd
  exact f.interior ht.2.2 (by omega) (by omega) hd
end TrioCycle
end ZeroSpacing

