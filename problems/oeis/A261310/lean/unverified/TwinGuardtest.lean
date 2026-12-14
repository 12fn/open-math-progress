import GuardSlots
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

structure TwinSlot (b n t p q r A : ℕ) : Prop where
  left : b+r ≤ t
  right : t+r ≤ prevJump b n n
  common : CommonSlot t p q r
  square : q^2 ∣ X t
  before : PreClear (t-r) p q A
  after : PreClear t p q A
  start : ∀ j, t < j → j ≤ t+p → p ∣ X j → ¬p*A ∣ X j

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem twins (ha : 6 ≤ p^k) : ∃ t, TwinSlot b n t p q r (p^k) := by
  obtain ⟨⟨hp,hp'⟩,⟨hq1,hq'⟩,hr1,hr'⟩ := f.primes
  obtain ⟨hpq,hpr,_⟩ := f.coprimes
  let M := p*(q^2*r^2)
  have hm : 0 < M := Nat.mul_pos hp.pos (Nat.mul_pos (pow_pos hq1.pos 2) (pow_pos hr1.pos 2))
  have hq : q^2 ∣ M := dvd_mul_of_dvd_right (dvd_mul_right _ _) p
  have hr : r ∣ M := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) p)
  have hl := Nat.le_of_dvd hm hr
  obtain ⟨u,hu,hu',hdv⟩ := X_root b hm
    (hp'.mul_left ((hq'.pow_left 2).mul_left (hr'.pow_left 2)))
  let E := shadowSlots u M p (p^k) 6 (earlyPegs M q r)
  have he : E.card ≤ 5 := (shadow_count u _ hp.pos
    (hp'.mul_left (hp'.pow_left k)) (show M=p*(q^2*r^2) from rfl)
    (((hpq.pow_right 2).mul_right (hpr.pow_right 2)).pow_left k) ha).trans (early_card ..)
  have he' : ¬range 6 ⊆ E := by
    intro h
    have := card_le_card h
    rw [card_range] at this
    omega
  obtain ⟨i,hi,hni⟩ := not_subset.mp he'
  rw [mem_range] at hi
  let w := u+M*i
  have hw : M ∣ X w := X_add_multiple hdv i
  have ht : M ∣ X (w+M) := by simpa using X_add_multiple hw 1
  have hg := guard_of_shadow hp.pos hp' ((dvd_mul_right p (q^2*r^2)).trans hw) hi hni
  change Guarded w M p q r (p^k) at hg
  have hqt := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hq
  have hq0 := hqt.trans hw
  obtain ⟨hp0,hq2,hr0⟩ := f.compact
  have hv : M ≤ 2^110 := (Nat.mul_le_mul hp0.le (Nat.mul_le_mul
      (Nat.pow_le_pow_left hq2.le 2) (Nat.pow_le_pow_left hr0.le 2))).trans (by decide)
  have h0 : b ≤ w := hu.trans (Nat.le_add_right ..)
  refine ⟨w+M,by omega,?_,⟨(dvd_mul_right _ _).trans ht,hqt.trans ht,hr.trans ht⟩,hq.trans ht,
    ?_,hg.clear f.pq hq' hq0 (.inl rfl),hg M (mem_insert_self _ _)⟩
  · have := Nat.mul_le_mul_left M hi.le
    have := f.duration
    unfold w
    omega
  rw [show w+M-r=w+(M-r) by omega]
  exact hg.clear f.pq hq' hq0 (.inr rfl)

theorem guarded_fire (hr : q+2*p < r) (ht : b+r ≤ t) (hn : t ≤ prevJump b n n)
    (hd : r ∣ X t) (ha : p^k ≤ q) (hg : PreClear (t-r) p q (p^k)) : r ∣ g t := by
  by_contra he
  obtain ⟨i,hi,hit,hj⟩ := f.chain.first_from (by omega : b < t) hn
  have hh := f.short_wait hi
  change i-prevJump b n i ≤ r at hh
  have hf (j : ℕ) (h1 : t-r < j) (h2 : j ≤ i) : ¬r ∣ g j := by
    intro hjr
    have hx := hjr.trans (size_X j)
    have hc := f.primes.2.2.2
    rcases lt_trichotomy j t with h|rfl|h
    · have := slot_separation h hc hx hd
      omega
    · exact he hjr
    have := slot_separation h hc hd hx
    omega
  have hb := f.outside_bound (by omega) hg ha hi (by omega) hf
  have hm := Nat.minFac_dvd (g i)
  rcases f.least hi with h|h|h <;> rw [h] at hm
  · have := hb.2 hm
    omega
  · have := hb.1 hm
    omega
  exact hf i (by omega) le_rfl hm
end TrioCycle
end ZeroSpacing

