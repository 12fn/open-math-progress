import FaultBand
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}

def SharpPartner (p r : ℕ) : Prop :=
  OpenPartner p r ∧
    (((p-32).Prime ∧ ∀ c ≥ 2, c < r → (p*c-32).Prime → p^17 ≤ c^24) ∨
      ∃ q : ℕ, q.Prime ∧ q < r ∧ p^34 < q^41 ∧ (p*q-32).Prime)

lemma prior_to_single (hf : FastControl B) (hb : B^10 ≤ p) (hi : 3 ≤ i)
    (he : a i = p) (hy : a (i+1) = p*r) (hp : p.Prime)
    (hc : 2 ≤ c) (hlt : c < r) (ht : (p*c-32).Prime) : p^17 ≤ c^24 := by
  have hge := ht.two_le
  have heq : p*c-32+32 = p*c := by omega
  obtain ⟨k,hk,hki,hke⟩ := saturated (by omega : 2 ≤ i) hp (by rw [he]) ht
    (by rw [heq]; exact dvd_mul_right _ _)
    (by rw [heq,hy]; exact Nat.mul_lt_mul_of_pos_left hlt hp.pos)
  rw [heq] at hke
  have hbig := hf.1
  have hl := (lg_bound hbig hb).1
  have hpc := lt_mul_of_one_lt_right hp.pos hc
  have hk3 : 3 ≤ k := by
    by_contra! hle
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  obtain ⟨hw,hd⟩ := entering hk3
  have hs := joint_spec (by omega : 2 ≤ k-1)
  rw [hke] at hd
  have hwd : joint (k-1) ∣ c := by
    rcases hw.dvd_mul.mp hd with hd|hd
    · have hw' := (Nat.prime_dvd_prime_iff_eq hw hp).mp hd
      have hh := later_ge hs.1 (by omega : k-1+1 ≤ i) hw hs.2.2.1
        (by rw [he,hw'])
      rw [Nat.sub_add_cancel (by omega)] at hh
      omega
    exact hd
  have hh := hf.2 _ hs.1 _ hw.two_le hs.2.2.1
  rw [Nat.sub_add_cancel (by omega),hke,lg_prod hp.pos (by omega)] at hh
  have hle := lg_le hw.pos (Nat.le_of_dvd (by omega) hwd)
  have hb' := (lg_bound hbig hb).2
  apply le_of_lg (by positivity)
  rw [lg_pow,lg_pow]
  norm_num
  rcases le_total (lg B) (lg (joint (k-1))) with h1|h1
  · rw [max_eq_right h1] at hh; linarith
  rw [max_eq_left h1] at hh
  linarith [lg_pos hp.one_lt,lg_pos hc]

lemma sharp_partner (hf : FastControl B) (hi : 3 ≤ i) (hb : B^10 ≤ joint i)
    (hg : 0 < climb i) (hh : ¬BadCovered i) :
    SharpPartner (joint i) (incoming (i+1)) := by
  have ho := open_partner hf hi hb hg hh
  have hc := climb_spec hi hg
  have hs := joint_spec (by omega : 2 ≤ i)
  have ht : (a i-32).Prime := sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i))
  refine ⟨ho,?_⟩
  by_cases he : a i = joint i
  · exact Or.inl ⟨by rwa [he] at ht,fun _ h1 h2 h3 =>
      prior_to_single hf hb hi he hc.2.1 ho.1 h1 h2 h3⟩
  obtain ⟨q,hq⟩ := hs.2.2.1
  have hq2 : 2 ≤ q := by
    have := (a_odd_and_ge_35 hs.1).2
    by_contra! hle
    rcases (show q = 0 ∨ q = 1 by omega) with h0|h1
    · rw [h0,mul_zero] at hq; omega
    rw [h1,mul_one] at hq; contradiction
  have hn : face (joint i) (a i) ≤ incoming i := le_of_not_gt (hf.no_switch hi hg hb)
  have hlt : q < incoming (i+1) := by
    rw [hq,face_mul ho.1.pos] at hn
    exact (le_max_right _ _).trans_lt (hn.trans_lt hc.1)
  rw [hq] at ht
  have hpr := (ho.2.2.2.2.2 _ hq2 hlt.le ht).1
  refine Or.inr ⟨q,hpr,hlt,?_,ht⟩
  have hctrl := hf.2 i hs.1 q hq2 (by rw [hq]; exact dvd_mul_left _ _)
  have hl := lg_lt (pow_pos ho.1.pos 2) hc.2.2.1
  rw [lg_pow] at hl
  norm_num at hl
  apply lt_of_lg (pow_pos hpr.pos _)
  rw [lg_pow,lg_pow]
  norm_num
  rcases le_total (lg B) (lg q) with h1|h1
  · rw [max_eq_right h1] at hctrl; linarith
  rw [max_eq_left h1] at hctrl
  linarith [(lg_bound hf.1 hb).2,lg_pos ho.1.one_lt]

theorem sharp_alternative (hn : ¬Perm) :
    (∀ b ≥ 3, FastGaps b) ∨
      (PureWindows ∧ (∀ D, ∃ p > D, ∃ r, SharpPartner p r) ∧
        ∃ B, FastControl B ∧ (ManyNearly ∨ FewFaults B)) := by
  rcases explicit_fault_alternatives hn with h | ⟨hw,_,B,hf,hc⟩
  · exact Or.inl h
  refine Or.inr ⟨hw,fun D => ?_,B,hf,hc⟩
  obtain ⟨i,hi,hd,hb,hg,hh⟩ := fast_uncovered hn hf D
  exact ⟨_,hd,_,sharp_partner hf hi hb hg hh⟩

#print axioms sharp_alternative

