import steep
namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292
variable {n L p M X v B : ℕ}

theorem Portion.fraction_cap (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hv : 0 < v) (hx : p^v ∣ X) (hb : 0 < B) (hn : 8*B < n)
    (he : ∀ a : ℕ, p^v ≤ 2^a → n ≤ B*a) :
    p ≤ 2^(640*B*L) := by
  have hpX := (dvd_pow_self p hv.ne').trans hx
  have hd := hpX.trans hh.dvd
  obtain ⟨k,hk,hkn,hpk⟩ := old_at hbad hp hd
  let w := (2^n-n).factorization p
  have hle : v ≤ w := (hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp (hx.trans hh.dvd)
  have hu (a : ℕ) (ha : p^w ≤ 2^a) := he a ((Nat.pow_le_pow_right hp.pos hle).trans ha)
  by_contra! hl
  have ht : 0 < 8*B := by positivity
  have hlo : 2^(80*(8*B)*L) < p := by rw [show 80*(8*B)=640*B by ring]; exact hl
  rcases lifted_power_bound h.up hk hkn hp (hv.trans_le hle) ht
    (Nat.lt_mul_div_succ n ht).le hlo hpk (Nat.ordProj_dvd _ _) with ⟨hr,htr⟩|hs
  · have hnk := hu k ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) htr).trans
      (Nat.sub_le _ _))
    apply hh.clean p hp hpX _ k hr htr
    apply no_power_two_ratio (D := 0) hr _ hnk hpk hd
    rw [pow_zero,one_mul]
    apply (Nat.pow_le_pow_left h.up B).trans_lt
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by nlinarith only [show 0 ≤ L*B by positivity] : L*B ≤ 640*B*L)).trans_lt hl
  nlinarith only [hu _ hs,hn,Nat.mul_div_le n (8*B)]

theorem Portion.secondary_cap (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hv : 0 < v) (hx : p^v ∣ X)
    (he : n < 4*L^26*(Nat.log 2 (p^v)+1)) :
    p ≤ 2^(5120*L^27) := by
  have hl := h.lo
  have h1 := h.lower (by decide : 26 ≤ 63)
  rw [show 5120*L^27 = 640*(8*L^26)*L by ring]
  apply hh.fraction_cap h hbad hp hv hx (by positivity)
  · have := h.parts.1
    omega
  intro a ha
  have hu := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 (pow_pos hp.pos v).ne').trans ha)
  nlinarith only [h1,he,Nat.mul_le_mul_left (L^26) hu]

#print axioms Portion.fraction_cap
#print axioms Portion.secondary_cap
end PrimeCollision.PairGrid
