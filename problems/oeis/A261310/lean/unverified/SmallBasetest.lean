import SlotWidth
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

theorem no_product (ht : p ∣ X t) (hu : q ∣ X t) (hc : p.Coprime q) (h1 : t < i)
    (h2 : i ≤ t+D) (h3 : D < p*q) (hp : p ∣ g i) (hq : q ∣ g i) : False := by
  have hm := hc.mul_dvd_of_dvd_of_dvd ht hu
  have he := slot_separation h1 ((x_coprime t).of_dvd_left hm) hm
    ((hc.mul_dvd_of_dvd_of_dvd hp hq).trans (size_X _))
  omega

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem distinct_free (hs : ChosenSlot b n t p q r (p^1) D) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i ≤ t+D) (h3 : D < p*q) :
    g i = p ∨ g i = q ∨ g i = r := by
  have hx : g i = (g i).minFac := by
    apply Nat.dvd_antisymm _ (Nat.minFac_dvd _)
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro x a hx ha
    by_cases he : a = 0
    · simp [he]
    have hh := f.reduced hs hi h1 h2 hx he ha
    have h : a=1 := by omega
    rw [h,pow_one] at ha ⊢
    have hd := Nat.minFac_dvd (g i)
    have hm := f.least hi
    have hk := hs.common
    have hpq := no_product hk.1 hk.2.1 f.coprimes.1 h1 h2 h3
    have hpr := no_product hk.1 hk.2.2 f.coprimes.2.1 h1 h2
      (h3.trans_le (Nat.mul_le_mul_left p f.qr.le))
    have hqr := no_product hk.2.1 hk.2.2 f.coprimes.2.2 h1 h2
      (h3.trans_le (Nat.mul_le_mul f.pq.le f.qr.le))
    rcases hh with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases hm with h|h|h <;> rw [h] at hd ⊢ <;>
      first | exact dvd_refl _ | contradiction | solve_by_elim
  rw [hx]
  exact f.least hi

theorem baseline (hq : 890 ≤ q) (hp : 890 ≤ p^k) :
    ∃ t, ChosenSlot b n t p q r (p^k) (12*r) := by
  have := f.ratio
  have := f.max_lt
  exact f.choose_slot (F:=432) (G:=12) (by decide) hq hp (by decide) (by omega) le_rfl (by omega)

theorem least_small : p < 890 := by
  by_contra! h
  have hq := h.trans f.pq.le
  obtain ⟨t,hs⟩ := f.baseline (k:=1) hq (by simpa using h)
  obtain ⟨l,hw,hl,he⟩ := f.wide_word hs.base hs.finish
  have hm : 12*r < p*q := by
    have := f.ratio
    have := Nat.mul_le_mul_right q h
    omega
  have hh : l.length ≤ 11 := by
    apply hw.three_length (S:={p,q,r})
    · intro x hx
      obtain ⟨i,hi,h1,h2,rfl⟩ := he x hx
      simpa using f.distinct_free hs hi h1 h2 hm
    · have := f.pq
      have := f.qr
      rw [card_insert_of_notMem (by simp;omega),card_pair f.qr.ne]
    intro x hx
    simp at hx
    have := f.qr
    omega
  omega
end TrioCycle
end ZeroSpacing

