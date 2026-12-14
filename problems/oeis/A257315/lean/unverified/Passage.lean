import Marks
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}

lemma MarkUp.pair (h : MarkUp H i) :
    ∃ r t : ℕ, r.Prime ∧ H < lg r ∧ 0 < t ∧ a (i+1) = joint i * (r*t) := by
  obtain ⟨hi,hx,r,hr,hd,hl⟩ := h
  have hs := joint_spec (by omega : 2 ≤ i)
  have hp := Mark.le hx hs.2.1 hs.2.2.1
  have hne : joint i ≠ r := fun he => hl.not_ge (he ▸ hp)
  obtain ⟨t,ht⟩ := ((Nat.coprime_primes hs.2.1 hr).mpr hne).mul_dvd_of_dvd_of_dvd
    hs.2.2.2 hd
  have ht' : 0 < t := by
    have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
    by_contra! hle
    rw [show t = 0 by omega,mul_zero] at ht
    omega
  exact ⟨r,t,hr,hl,ht',by rwa [← mul_assoc]⟩

lemma MarkUp.log_floor (h : MarkUp H i) :
    lg (joint i) ≤ H ∧ lg (joint i) + H < lg (a (i+1)) := by
  obtain ⟨r,t,hr,hl,ht,he⟩ := h.pair
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i)
  refine ⟨Mark.le h.2.1 hs.2.1 hs.2.2.1,?_⟩
  rw [he,lg_prod hs.2.1.pos (Nat.mul_pos hr.pos ht)]
  exact add_lt_add_right (hl.trans_le (lg_le hr.pos (Nat.le_mul_of_pos_right _ ht))) _

lemma MarkUp.high (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B) :
    J < lg (joint i) ∧ 17 * H < 24 * lg (joint i) := by
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have hh := hf.2 i hs.1 _ hs.2.1.two_le hs.2.2.1
  have hp := lg_pos hs.2.1.one_lt
  obtain ⟨_,hl⟩ := h.log_floor
  obtain ⟨_,_,_,_,_⟩ := w
  rcases le_total (lg B) (lg (joint i)) with h1|h1
  · rw [max_eq_right h1] at hh; constructor <;> linarith
  rw [max_eq_left h1] at hh; exfalso; linarith

lemma MarkUp.large_factor (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B)
    (ht : 2 ≤ t) (hd : t ∣ a i) : 17 * H < 24 * lg t := by
  have hi := h.1
  have hh := hf.2 i (by omega) _ ht hd
  have hl := h.log_floor.2
  have hp := (h.high w hf).2
  obtain ⟨_,_,_,_,_⟩ := w
  rcases le_total (lg B) (lg t) with h1|h1
  · rw [max_eq_right h1] at hh; linarith
  rw [max_eq_left h1] at hh; linarith

lemma MarkUp.small_term (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B) :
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
    have hu' := h.large_factor w hf hu.two_le ((Nat.minFac_dvd _).trans hcd)
    have hh := lg_pow_le hu.pos (show c.minFac^2 ≤ c^1 by
      rw [pow_one]; exact Nat.minFac_sq_le_self hc0 hcomp.2)
    norm_num at hh
    have hs' := joint_spec (by omega : 2 ≤ i-1)
    have hl := hf.2 (i-1) hs'.1 _ hw.two_le hs'.2.2.1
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
    Or.inr ⟨q,hq,h.large_factor w hf hq.two_le hqd,hq',he⟩⟩


lemma MarkUp.distinct (h : MarkUp H i) (h' : MarkUp H j) (w : LogWindow B J H)
    (hf : FastControl B) (hl : i < j) : joint i ≠ joint j := by
  intro he
  have hi := h.1
  have hj := h'.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have hd := (joint_spec (by omega : 2 ≤ j)).2.2.1
  rw [← he] at hd
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hh := lg_le (by omega : 0 < a (i+1))
    (later_ge hs.1 hl hs.2.1 hs.2.2.1 hd)
  have hx := (h'.small_term w hf).1
  rw [← he] at hx
  exact h.log_floor.2.not_ge (hh.trans hx)

lemma MarkUp.triple (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B)
    (hr : r.Prime) (hr' : H < lg r) (ht : 2 ≤ t) (he : a (i+1) = joint i * (r*t)) :
    MarkDown J (i+1) := by
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have hp := hs.2.1
  have hl := h.log_floor.1
  have hh := (h.high w hf).1
  have hbl := w.base_lt.1.trans hh
  have htop := hf.2 i hs.1 _ hp.two_le hs.2.2.1
  rw [max_eq_right hbl.le,he,lg_prod hp.pos (Nat.mul_pos hr.pos (by omega)),
    lg_prod hr.pos (by omega)] at htop
  have htd : t ∣ a (i+1) := by rw [he]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hy := hf.2 (i+1) (by omega) t ht htd
  have hsmall : lg (a (i+1+1)) < lg (joint i) := by
    have := lg_pos hp.one_lt
    rcases le_total (lg B) (lg t) with h1|h1
    · rw [max_eq_right h1] at hy; linarith
    rw [max_eq_left h1] at hy; linarith [w.base]
  have hs' := joint_spec (by omega : 2 ≤ i+1)
  have hz := hs'.2.1
  have hy' := (a_odd_and_ge_35 (by omega : 2 ≤ i+1+1)).2
  have hzl := (lg_le hz.pos (Nat.le_of_dvd (by omega) hs'.2.2.2)).trans_lt hsmall
  have hz' : joint (i+1) ≠ joint i := fun he' => hzl.ne (congrArg lg he')
  have hzr : joint (i+1) ≠ r := fun he' => (hzl.trans (hl.trans_lt hr')).ne (congrArg lg he')
  have hd := hs'.2.2.1
  rw [he] at hd
  have hzt := (hz.dvd_mul.mp ((hz.dvd_mul.mp hd).resolve_left
    (fun hd' => hz' ((Nat.prime_dvd_prime_iff_eq hz hp).mp hd')))).resolve_left
    (fun hd' => hzr ((Nat.prime_dvd_prime_iff_eq hz hr).mp hd'))
  have hzt' := lg_le hz.pos (Nat.le_of_dvd (by omega) hzt)
  obtain ⟨q,hq,hqd,hql⟩ := h.2.2
  exact w.fast_down hf (by omega) ⟨q,hq,hqd,w.base_lt.2.trans hql⟩
    (by linarith [w.lo,w.pos]) (by linarith [w.pos])

#print axioms MarkUp.triple

