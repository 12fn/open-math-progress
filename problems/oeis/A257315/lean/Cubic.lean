import MeshCount
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}

def DirectUp (H : ℝ) (i : ℕ) : Prop := 3*lg (a i).minFac ≤ 2*H

open scoped Classical in
noncomputable def capSource (H : ℝ) (i : ℕ) : ℕ :=
  if DirectUp H i then (a i).minFac else joint (i-2)

structure HighEnough (l B : ℕ) (H : ℝ) : Prop where
  positive : 0 < H
  start : lg (capped 4) ≤ H
  floor : 2*l*lg B ≤ H

lemma HighEnough.lift (h : HighEnough l B H) (hr : Regime l B)
    (hi : 2 ≤ i) (hp : p.Prime) (hd : p ∣ a i)
    (hy : H < 2 * lg (a (i+1))) :
    B < p ∧ H < 2*l*lg p ∧ a (i+1) ≤ p^l := by
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hb : B < p := by
    by_contra! hle
    have ht := lg_le (by omega : 0 < a (i+1)) ((hr.2.2.1 B le_rfl).2 i hi p hp hd hle)
    rw [lg_pow] at ht
    linarith [h.floor]
  have ht := (hr.2.2.1 _ hb.le).2 i hi _ hp hd le_rfl
  have hh := lg_le (by omega : 0 < a (i+1)) ht
  rw [lg_pow] at hh
  exact ⟨hb,by linarith,ht⟩

lemma CapUp.direct (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H)
    (hd : DirectUp H i) :
    CapSource l H (a i).minFac := by
  have hi := h.1
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hp := Nat.minFac_prime (by omega : a i ≠ 1)
  have hy := h.sizes.2.1
  have hs := ht.lift hr (by omega : 2 ≤ i) hp (Nat.minFac_dvd _) (by linarith [ht.positive])
  refine ⟨⟨i+1,hp,i,Nat.lt_succ_self _,by omega,Nat.minFac_dvd _,?_⟩,hs.2.1,hd⟩
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  apply le_of_lg (by positivity)
  rw [lg_pow,lg_pow]
  norm_num
  unfold DirectUp at hd
  linarith

lemma CapUp.no_repeat (h : CapUp H i) (h' : CapUp H j) (hij : i < j)
    (hp : p.Prime) (hd : p ∣ a i) (hd' : p ∣ a j) : False := by
  have hi := h.1
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hl := lg_le (by omega : 0 < a (i+1)) (later_ge (by omega : 2 ≤ i) hij hp hd hd')
  exact h.sizes.2.1.not_ge (hl.trans h'.sizes.1)

lemma CapUp.indirect (h : CapUp H i) (hd : ¬DirectUp H i) :
    (a i).Prime ∧ 2*H < 3*lg (a i) ∧ lg (a (i-1)) ≤ H ∧
      ∃ d, 2 ≤ d ∧ d^2 < a i ∧ a (i-1) = a i*d := by
  have hi := h.1
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  unfold DirectUp at hd
  push Not at hd
  have hl := h.sizes.1
  have hp : (a i).Prime := by
    by_contra hn
    have hh := lg_le (pow_pos (Nat.minFac_prime (by omega : a i ≠ 1)).pos 2)
      (Nat.minFac_sq_le_self (by omega : 0 < a i) hn)
    rw [lg_pow] at hh
    norm_num at hh
    linarith [Real.log_natCast_nonneg (a i).minFac,show 0 ≤ lg (a i).minFac from
      Real.log_natCast_nonneg _]
  rw [hp.minFac_eq] at hd
  have he : capped i = a (i-1) := by
    have hu : capped i < a i^2 := by
      apply lt_of_lg (by positivity)
      rw [lg_pow]
      norm_num
      linarith [h.2.1,lg_pos hp.one_lt]
    have hv : capped i < a (i+1) := by
      apply lt_of_lg (by have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2; omega)
      exact h.2.1.trans_lt h.sizes.2.1
    unfold capped at *
    rw [if_pos hp] at hu hv ⊢
    omega
  have hle := h.2.1
  rw [he] at hle
  obtain ⟨d,hd'⟩ := (prime_neighbors (by omega) hp).1
  have hd2 : 2 ≤ d := by
    have := (a_odd_and_ge_35 (by omega : 2 ≤ i-1)).2
    by_contra! hle'
    rcases (show d = 0 ∨ d = 1 by omega) with h0|h1
    · rw [h0,mul_zero] at hd'; omega
    rw [h1,mul_one] at hd'
    exact a_ne_of_lt (by omega : 1 ≤ i-1) (by omega : i-1 < i) hd'
  refine ⟨hp,hd,hle,d,hd2,?_,hd'⟩
  rw [hd',lg_prod hp.pos (by omega)] at hle
  apply lt_of_lg hp.pos
  rw [lg_pow]
  norm_num
  linarith


def CubicFriend (l b p q : ℕ) : Prop :=
  q.Prime ∧ (q-32).Prime ∧ p^2 < q ∧
  ∃ d, 2 ≤ d ∧ d^2 < q ∧ p ∣ d ∧ p^3 < q*d ∧ q*d ≤ p^l ∧
    (q*d-32).Prime ∧ ClearTo b p (q*d) ∧ ClearTo b q (q*d) ∧
    ∀ v ≥ 2, v ≤ d → (q*v-32).Prime → ∃ s : ℕ,
      s.Prime ∧ s ∣ v ∧ s^3 < q*v ∧ q*v ≤ s^l ∧ ClearTo b s (q*v)

lemma CapUp.indirect_source (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H)
    (hd : ¬DirectUp H i) :
    CapSource l H (joint (i-2)) ∧ joint (i-2)^3 < a (i-1) ∧
      a (i-1) ≤ joint (i-2)^l ∧ joint (i-2) ≠ a i := by
  obtain ⟨hq,hq',hle,d,hd2,hds,he⟩ := h.indirect hd
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i-2)
  have hidx : i-2+1 = i-1 := by omega
  have hh := hs.2.2.2
  rw [hidx] at hh
  have hx : a i < a (i-1) := by rw [he]; exact lt_mul_of_one_lt_right hq.pos hd2
  have hne : joint (i-2) ≠ a i := by
    intro hq''
    have hv := later_ge hs.1 (by omega : i-2+1 ≤ i) hs.2.1 hs.2.2.1 (dvd_of_eq hq'')
    rw [hidx] at hv
    exact hx.not_ge hv
  rw [he] at hh
  have hpd := (hs.2.1.dvd_mul.mp hh).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hs.2.1 hq).mp h))
  have hl := Nat.le_of_dvd (by omega) hpd
  have hc : joint (i-2)^3 < a (i-1) := by
    rw [pow_succ,he]
    exact Nat.mul_lt_mul_of_lt_of_le ((Nat.pow_le_pow_left hl 2).trans_lt hds) hl (by omega)
  have hhi : H < 2*lg (a (i-2+1)) := by
    rw [hidx]
    linarith [lg_lt hq.pos hx,ht.positive]
  obtain ⟨_,hu,hb⟩ := ht.lift hr hs.1 hs.2.1 hs.2.2.1 hhi
  rw [hidx] at hb
  refine ⟨⟨⟨i,hs.2.1,i-2,by omega,hs.1,hs.2.2.1,?_⟩,hu,?_⟩,hc,hb,hne⟩
  · rw [hidx]; exact hc.le.trans (Nat.le_self_pow (by decide) _)
  have hh' := lg_lt (pow_pos hs.2.1.pos 3) hc
  rw [lg_pow] at hh'
  norm_num at hh'
  linarith [ht.positive]

lemma CapUp.source (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H) :
    CapSource l H (capSource H i) := by
  classical
  unfold capSource
  split
  · exact h.direct hr ht ‹_›
  · exact (h.indirect_source hr ht ‹_›).1


lemma CapUp.cubic_friend (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H)
    (hd : ¬DirectUp H i) (hs : Sealed b D) (hb : B ≤ D) (hD : 2*l*lg D ≤ H) :
    CubicFriend l b (capSource H i) (a i) := by
  classical
  unfold capSource
  rw [if_neg hd]
  obtain ⟨hq,hq',hle,d,hd2,hds,he⟩ := h.indirect hd
  have hi := h.1
  have hj := joint_spec (by omega : 2 ≤ i-2)
  have hidx : i-2+1 = i-1 := by omega
  obtain ⟨hsrc,hcube,hbound,hne⟩ := h.indirect_source hr ht hd
  have hp := hsrc.big hr.1 hD
  have hh := hj.2.2.2
  rw [hidx,he] at hh
  have hpd := (hj.2.1.dvd_mul.mp hh).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hj.2.1 hq).mp h))
  have hl := Nat.le_of_dvd (by omega) hpd
  have hsq := (Nat.pow_le_pow_left hl 2).trans_lt hds
  have hlg := (a_odd_and_ge_35 hj.1).2
  have hgt := hp.trans_le (Nat.le_of_dvd (by omega) hj.2.2.1)
  have hcl := hs.2 _ hj.1 hgt _ hj.2.1 hj.2.2.1
  rw [hidx,he] at hcl
  rw [he] at hcube hbound
  have hqD : D^l < a i := by
    have hD35 := hs.1
    apply lt_of_lg hq.pos
    rw [lg_pow]; linarith [ht.positive]
  have hqD' := (Nat.le_self_pow (by have := hr.1; omega : l ≠ 0) D).trans_lt hqD
  have hqy : a i*d < a (i+1) := by
    rw [← he]
    apply lt_of_lg (by have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2; omega)
    exact hle.trans_lt h.sizes.2.1
  have hqc := hs.2 i (by omega) hqD' _ hq (dvd_refl _)
  have hdpr : (a i*d-32).Prime := by
    rw [← he]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i-1))
  refine ⟨hq,sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i)),hsq,
    d,hd2,hds,hpd,hcube,hbound,hdpr,hcl,
    fun z hz hzd hzle => hqc z hz hzd (hzle.trans hqy.le),?_⟩
  intro v hv hvd hvp
  have he' : a i*v-32+32 = a i*v := by have := hvp.two_le; omega
  obtain ⟨k,hk,hki,hke⟩ := saturated (by omega : 2 ≤ i) hq (dvd_refl _) hvp
    (by rw [he']; exact dvd_mul_right _ _) (by
      rw [he']; exact (Nat.mul_le_mul_left _ hvd).trans_lt hqy)
  rw [he'] at hke
  obtain ⟨r,hDr,hpr,hrd,hrb,j,hjr,hje⟩ := entered_before hs.1 hqD
    (hs.1.trans_lt hqD') (fun m hm => (hr.2.2.1 _ (hb.trans hm)).2)
    hq rfl hk hki hv hke
  have hrv := Nat.le_of_dvd (by omega) hrd
  have hr3 : r^3 < a i*v := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_lt_of_le
      ((Nat.pow_le_pow_left (hrv.trans hvd) _).trans_lt hds) hrv (by omega)
  have hx := (a_odd_and_ge_35 hjr.1).2
  have hclear := hs.2 _ hjr.1 (hDr.trans_le (Nat.le_of_dvd (by omega) hjr.2.2.1))
    r hpr hjr.2.2.1
  exact ⟨r,hpr,hrd,hr3,hrb,by rwa [hje] at hclear⟩

#print axioms CapUp.cubic_friend

