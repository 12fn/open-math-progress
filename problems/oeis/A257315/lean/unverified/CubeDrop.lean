import CubeCross
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {S T w : ℕ}

structure CubeFee (S p c : ℕ) : Prop where
  two : 2 ≤ c
  lt : c < p
  ok : (p*c-32).Prime
  low : ∃ t : ℕ, t.Prime ∧ t ∣ c ∧ t^2 ≤ S ∧
    ∀ r : ℕ, r.Prime → r ∣ c → S < r → t^3 < r

lemma CubeFee.entry (h : CubeFee S p c) (hp : S < p)
    (hw : w.Prime) (hd : w ∣ c) (hle : p*c ≤ w^3)
    (ht : t.Prime) (htd : t ∣ c) (hts : t^2 ≤ S) : t^3 < p := by
  have hc := h.two
  have hw' : p ≤ w^2 := by
    apply Nat.le_of_mul_le_mul_right _ hw.pos
    rw [← pow_succ]
    exact (Nat.mul_le_mul_left p (Nat.le_of_dvd (by omega) hd)).trans hle
  have hne : w ≠ t := by intro he; rw [he] at hw'; omega
  have hm := ((Nat.coprime_primes hw ht).mpr hne).mul_dvd_of_dvd_of_dvd hd htd
  have hl := Nat.pow_le_pow_left (Nat.le_of_dvd (by omega : 0 < c) hm) 3
  rw [mul_pow] at hl
  have hcd := h.lt
  apply Nat.lt_of_mul_lt_mul_left _ (a := p*c)
  calc
    p*c*t^3 ≤ w^3*t^3 := Nat.mul_le_mul_right _ hle
    _ ≤ c^3 := hl
    _ < p*c*p := by
      rw [show c^3 = c^2*c from pow_succ _ 2, mul_right_comm p c p, ← sq]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hcd (by decide)) (by omega)

lemma cube_low_out (hc : CubeBand S (S^2)) (hi : 3 ≤ i)
    (ht : t.Prime) (htd : t ∣ a i) (hts : t^2 ≤ S)
    (hr : joint i ≤ S) : incoming (i+1) ≤ S := by
  have hp := joint_spec (by omega : 2 ≤ i)
  have hle := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have ht' := (Nat.le_self_pow (by decide : 2 ≠ 0) t).trans hts
  have hl : a (i+1) ≤ joint i * S := by
    have hs := Nat.le_mul_of_pos_left S hp.2.1.pos
    rcases le_total (joint i) t with h|h
    · apply (hc.2 _ hp.1 _ hp.2.1.two_le (hr.trans hle) hp.2.2.1).trans
      apply max_le hs
      rw [show joint i ^ 3 = joint i * joint i ^ 2 from pow_succ' _ 2]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h 2).trans hts)
    apply (hc.2 _ hp.1 _ ht.two_le (ht'.trans hle) htd).trans
    apply max_le hs
    rw [show t^3 = t*t^2 from pow_succ' _ 2]
    exact Nat.mul_le_mul h hts
  rw [incoming_next,face,max_le_iff]
  exact ⟨hr,(Nat.div_le_div_right hl).trans_eq (Nat.mul_div_cancel_left _ hp.2.1.pos)⟩


lemma CubeFee.drop (h : CubeFee S p c) (hc : CubeBand S (S^2))
    (hp : p.Prime) (hsp : S < p) (hup : p ≤ S^2) (hi : 3 ≤ i) (he : a i = p*c) :
    FDown S i := by
  have h2 := h.two
  have h3 := h.lt
  have h4 := hc.1
  have hp' : p ∣ a i := by rw [he]; exact dvd_mul_right _ _
  obtain ⟨hw,hwd⟩ := entering hi
  have hgt := hsp.trans_le (prime_le_face
    (by rw [he]; exact Nat.mul_pos hp.pos (by omega)) hw hwd hp hp')
  obtain ⟨t,ht,htd,hts,hall⟩ := h.low
  have htd' : t ∣ a i := by rw [he]; exact htd.trans (dvd_mul_left _ _)
  have hle := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hu := hc.2 i (by omega) t ht.two_le ((Nat.le_self_pow (by decide : 2 ≠ 0) t).trans (hts.trans hle)) htd'
  refine ⟨hi,hgt,cube_low_out hc hi ht htd' hts ?_⟩
  have hs := joint_spec (by omega : 2 ≤ i)
  have hd := hs.2.2.1
  rw [he] at hd
  rcases hs.2.1.dvd_mul.mp hd with hd|hd
  · exfalso
    have hd' := hs.2.2.2
    rw [(Nat.prime_dvd_prime_iff_eq hs.2.1 hp).mp hd] at hd'
    have hprev := joint_spec (by omega : 2 ≤ i-1)
    have hu' : S < p*c := hsp.trans_le (Nat.le_mul_of_pos_right _ (by omega))
    rw [he] at hwd
    rcases hw.dvd_mul.mp hwd with hw'|hw'
    · have hp0 := hprev.2.2.1
      rw [(Nat.prime_dvd_prime_iff_eq hw hp).mp hw'] at hp0
      have hh := later_ge hprev.1 (by omega : i-1+1 ≤ i+1) hp hp0 hd'
      rw [Nat.sub_add_cancel (by omega),he] at hh
      have ht3 : t^3 < p*c := by
        rw [show t^3 = t^2*t from pow_succ _ 2]
        exact (Nat.mul_lt_mul_of_pos_right (hts.trans_lt hsp) ht.pos).trans_le
          (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) htd))
      omega
    have ho := hc.2 _ hprev.1 _ hw.two_le ((Nat.le_of_dvd (by omega : 0 < c) hw').trans (h3.le.trans hup)) hprev.2.2.1
    rw [Nat.sub_add_cancel (by omega),he] at ho
    have ht3 := h.entry hsp hw hw' ((le_max_iff.mp ho).resolve_left hu'.not_ge) ht htd hts
    have hlo := Nat.le_of_dvd ((by decide : 0 < 35).trans_le
      (a_odd_and_ge_35 (Nat.le_succ_of_le hs.1)).2) hd'
    change p ≤ a (i+1) at hlo
    omega
  by_contra! hgt'
  have ht3 := hall _ hs.2.1 hd hgt'
  have hlo : joint i ≤ a (i+1) := Nat.le_of_dvd ((by decide : 0 < 35).trans_le
    (a_odd_and_ge_35 (Nat.le_succ_of_le hs.1)).2) hs.2.2.2
  omega

#print axioms CubeFee.drop

