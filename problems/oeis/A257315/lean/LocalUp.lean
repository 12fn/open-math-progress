import LocalDrop
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}

lemma MarkUp.high_local (h : MarkUp H i) (w : LogWindow B J H) (hf : FastRange B H) :
    J < lg (joint i) ∧ 17 * H < 24 * lg (joint i) := by
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have hh := (hf.at_low hi h.2.1).2.2 _ hs.2.1.two_le hs.2.2.1
  have hp := lg_pos hs.2.1.one_lt
  obtain ⟨_,hl⟩ := h.log_floor
  obtain ⟨_,_,_,_,_⟩ := w
  rcases le_total (lg B) (lg (joint i)) with h1|h1
  · rw [max_eq_right h1] at hh; constructor <;> linarith
  rw [max_eq_left h1] at hh; exfalso; linarith

lemma MarkUp.large_factor_local (h : MarkUp H i) (w : LogWindow B J H) (hf : FastRange B H)
    (ht : 2 ≤ t) (hd : t ∣ a i) : 17 * H < 24 * lg t := by
  have hi := h.1
  have hh := (hf.at_low hi h.2.1).2.2 _ ht hd
  have hl := h.log_floor.2
  have hp := (h.high_local w hf).2
  obtain ⟨_,_,_,_,_⟩ := w
  rcases le_total (lg B) (lg t) with h1|h1
  · rw [max_eq_right h1] at hh; linarith
  rw [max_eq_left h1] at hh; linarith

lemma MarkUp.small_term_local (h : MarkUp H i) (w : LogWindow B J H) (hf : FastRange B H) :
    lg (a i) ≤ lg (joint i) + H ∧
    (a i = joint i ∨ ∃ q : ℕ, q.Prime ∧ 17*H < 24*lg q ∧ lg q ≤ H ∧ a i = joint i*q) := by
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i)
  obtain ⟨hw,hd⟩ := entering hi
  obtain ⟨c,hc⟩ := hd
  have hx := (a_odd_and_ge_35 hs.1).2
  have hc0 : 0 < c := by
    by_contra! hle
    rw [show c = 0 by omega,mul_zero] at hc
    omega
  have hcd : c ∣ a i := by rw [hc]; exact dvd_mul_left _ _
  have hpd := hs.2.2.1
  rw [hc] at hpd
  have hcase : c = 1 ∨ c.Prime := by
    by_contra! hcomp
    have hu := Nat.minFac_prime hcomp.1
    have hu' := h.large_factor_local w hf hu.two_le ((Nat.minFac_dvd _).trans hcd)
    have hh := lg_pow_le hu.pos (show c.minFac^2 ≤ c^1 by
      rw [pow_one]; exact Nat.minFac_sq_le_self hc0 hcomp.2)
    norm_num at hh
    have hs' := joint_spec (by omega : 2 ≤ i-1)
    have hl := (hf.at_low hi h.2.1).1.2 _ hw.two_le hs'.2.2.1
    rw [Nat.sub_add_cancel (by omega),hc,lg_prod hw.pos hc0] at hl
    have hb := Mark.le h.2.1 hw (show joint (i-1) ∣ a i by rw [hc]; exact dvd_mul_right _ _)
    have hb' := w.base_lt
    have hw' := lg_pos hw.one_lt
    rcases le_total (lg B) (lg (joint (i-1))) with h1|h1
    · rw [max_eq_right h1] at hl; linarith [w.pos]
    rw [max_eq_left h1] at hl; linarith [w.base,w.hi,w.pos]
  have hshape : a i = joint i ∨ ∃ q : ℕ, q.Prime ∧ a i = joint i*q := by
    rcases hcase with rfl|hcp
    · rw [mul_one] at hpd hc
      exact Or.inl (hc.trans ((Nat.prime_dvd_prime_iff_eq hs.2.1 hw).mp hpd).symm)
    rcases hs.2.1.dvd_mul.mp hpd with hd|hd
    · exact Or.inr ⟨c,hcp,by rwa [(Nat.prime_dvd_prime_iff_eq hs.2.1 hw).mp hd]⟩
    exact Or.inr ⟨_,hw,by
      rw [(Nat.prime_dvd_prime_iff_eq hs.2.1 hcp).mp hd,mul_comm]; exact hc⟩
  rcases hshape with he|⟨q,hq,he⟩
  · exact ⟨by rw [he]; linarith [w.pos],Or.inl he⟩
  have hqd : q ∣ a i := by rw [he]; exact dvd_mul_left _ _
  have hq' := Mark.le h.2.1 hq hqd
  exact ⟨by rw [he,lg_prod hs.2.1.pos hq.pos]; linarith,
    Or.inr ⟨q,hq,h.large_factor_local w hf hq.two_le hqd,hq',he⟩⟩


lemma MarkUp.distinct_local (h : MarkUp H i) (h' : MarkUp H j) (w : LogWindow B J H)
    (hf : FastRange B H) (hl : i < j) : joint i ≠ joint j := by
  intro he
  have hi := h.1
  have hj := h'.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have hd := (joint_spec (by omega : 2 ≤ j)).2.2.1
  rw [← he] at hd
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hh := lg_le (by omega : 0 < a (i+1))
    (later_ge hs.1 hl hs.2.1 hs.2.2.1 hd)
  have hx := (h'.small_term_local w hf).1
  rw [← he] at hx
  exact h.log_floor.2.not_ge (hh.trans hx)

lemma MarkUp.fault_local (h : MarkUp H i) (w : LogWindow B J H) (hf : FastRange B H)
    (hh : SquareFault (joint i) c) :
    ∃ k, MarkDown J k ∧ LargestAt (joint i) k ∧ a k = joint i * c := by
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have hp := hs.2.1
  obtain ⟨hl,hf'⟩ := h.log_floor
  have hp' := (h.high_local w hf).1
  have hb : B^10 ≤ joint i := by
    apply le_of_lg hp.pos
    rw [lg_pow]; norm_num; exact w.base.trans hp'.le
  have hb' := hf.1
  have h35 : 35 < joint i := by
    have hh := (Nat.pow_lt_pow_right (by omega : 1 < B) (by decide : 1 < 10))
    rw [pow_one] at hh
    omega
  obtain ⟨hc,hcp,hpr,hbad⟩ := hh
  have hy : joint i*c < a (i+1) := by
    have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
    apply lt_of_lg (by omega)
    rw [lg_prod hp.pos (by omega)]
    linarith [lg_le (by omega : 0 < c) hcp]
  have he : joint i*c-32+32 = joint i*c := by
    have := hpr.two_le
    omega
  obtain ⟨k,hk,hki,hke⟩ := saturated hs.1 hp hs.2.2.1 hpr
    (by rw [he]; exact dvd_mul_right _ _) (by rwa [he])
  rw [he] at hke
  have hk3 : 3 ≤ k := by
    have := Nat.le_mul_of_pos_right (joint i) (by omega : 0 < c)
    by_contra! hle
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  have ht : BadTerm (joint i) k c := by
    refine ⟨hp,hk3,hke,hc,(Nat.pow_le_pow_left hcp _).trans
      (Nat.pow_le_pow_right hp.pos (by decide)),?_⟩
    exact hbad
  have hg := ht.largest hcp
  exact ⟨k,w.bad_down_local (hf.at_largest hk3 hg hl) ht hp' hl hcp,hg,hke⟩


#print axioms MarkUp.fault_local
