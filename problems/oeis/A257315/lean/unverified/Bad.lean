import Fast
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def BadFactor (p Y c : ℕ) : Prop :=
  2 ≤ c ∧ c^17 ≤ p^24 ∧ p*c ≤ Y ∧ (p*c-32).Prime ∧ (¬c.Prime ∨ c^2 ≤ p)

structure BadTerm (p i c : ℕ) : Prop where
  prime : p.Prime
  late : 3 ≤ i
  eq : a i = p*c
  big : 2 ≤ c
  size : c^17 ≤ p^24
  bad : ¬c.Prime ∨ c^2 ≤ p

lemma first_bad (hp : p.Prime) (hb : 35 < p) (hi : 2 ≤ i)
    (hd : p ∣ a i) (h : ∃ c, BadFactor p (a (i+1)) c) :
    ∃ k ≤ i+1, ∃ c, BadTerm p k c := by
  classical
  let c := Nat.find h
  obtain ⟨hc,hsize,hle,ht,hbad⟩ := (show BadFactor p (a (i+1)) c from Nat.find_spec h)
  have hlg := ht.two_le
  have he : p*c-32+32 = p*c := by omega
  obtain ⟨k,hk,hki,hke⟩ : ∃ k ≥ 1, k ≤ i+1 ∧ a k = p*c := by
    rcases hle.eq_or_lt with heq|hlt
    · exact ⟨i+1,by omega,le_rfl,heq.symm⟩
    obtain ⟨k,hk,hki,hke⟩ := saturated hi hp hd ht
      (by rw [he]; exact dvd_mul_right _ _) (by rwa [he])
    exact ⟨k,hk,by omega,hke.trans he⟩
  have hpc := Nat.le_mul_of_pos_right p (by omega : 0 < c)
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  exact ⟨k,hki,c,hp,hk3,hke,hc,hsize,hbad⟩

lemma BadTerm.sizes (h : BadTerm p i c) :
    0 < lg p ∧ 0 < lg c ∧ 17 * lg c ≤ 24 * lg p ∧ lg (a i) = lg p + lg c := by
  have hc := h.big
  have hh := lg_pow_le (by omega : 0 < c) h.size
  norm_num at hh
  exact ⟨lg_pos h.prime.one_lt,lg_pos hc,hh,by rw [h.eq,lg_prod h.prime.pos (by omega)]⟩

lemma BadTerm.factor (h : BadTerm p i c) (hf : FastControl B) (hd : t ∣ c) (ht : 2 ≤ t) :
    17 * lg (a (i+1)) ≤ 41 * max (lg B) (lg t) :=
  hf.2 _ ((by decide : 2 ≤ 3).trans h.late) _ ht
    (hd.trans (by rw [h.eq]; exact dvd_mul_left _ _))

lemma BadTerm.square (h : BadTerm p i c) (hf : FastControl B) (hb : B^10 ≤ p) :
    34 * lg (a (i+1)) ≤ 41 * max (lg p) (lg c) := by
  obtain ⟨hp,_,_,_⟩ := h.sizes
  have hB := (lg_bound hf.1 hb).2
  have hc := h.big
  rcases h.bad with hcomp|hs
  · have hpr := Nat.minFac_prime (by omega : c ≠ 1)
    have hpow := lg_pow_le hpr.pos (show c.minFac^2 ≤ c^1 by
      rw [pow_one]; exact Nat.minFac_sq_le_self (by omega) hcomp)
    norm_num at hpow
    have ht := h.factor hf (Nat.minFac_dvd _) hpr.two_le
    rcases le_total (lg B) (lg c.minFac) with h1|h1
    · rw [max_eq_right h1] at ht; linarith [le_max_right (lg p) (lg c)]
    rw [max_eq_left h1] at ht; linarith [le_max_left (lg p) (lg c)]
  have hpow := lg_pow_le (by omega : 0 < c) (show c^2 ≤ p^1 by rwa [pow_one])
  norm_num at hpow
  have ht := h.factor hf (dvd_refl _) hc
  rcases le_total (lg B) (lg c) with h1|h1
  · rw [max_eq_right h1] at ht; linarith [le_max_left (lg p) (lg c)]
  rw [max_eq_left h1] at ht; linarith [le_max_left (lg p) (lg c)]


lemma BadTerm.div (h : BadTerm p i c) (hq : q.Prime) (hd : q ∣ a i)
    (hne : q ≠ p) : q ∣ c := by
  rw [h.eq] at hd
  exact (hq.dvd_mul.mp hd).resolve_left (fun hh =>
    hne ((Nat.prime_dvd_prime_iff_eq hq h.prime).mp hh))

lemma BadTerm.small (h : BadTerm p i c) (hc : c.Prime) : 2 * lg c ≤ lg p := by
  have hs := lg_pow_le hc.pos (show c^2 ≤ p^1 by
    rw [pow_one]; exact h.bad.resolve_left (not_not.mpr hc))
  norm_num at hs
  exact hs

lemma BadTerm.before (h : BadTerm p i c) (hf : FastControl B) (hb : B^10 ≤ p)
    (hne : joint (i-1) ≠ p) :
    lg (a (i+1)) < lg p ∧ 24 * lg (a (i+1)) ≤ 17 * lg (incoming i) := by
  have hi := h.late
  have hs := joint_spec (by omega : 2 ≤ i-1)
  obtain ⟨hw,hd⟩ := entering hi
  obtain ⟨hp,hc,hsize,heq⟩ := h.sizes
  have hB := (lg_bound hf.1 hb).2
  have hh := hf.2 (i-1) hs.1 _ hw.two_le hs.2.2.1
  rw [Nat.sub_add_cancel (by omega)] at hh
  have hw' : 17*(lg p + lg c) ≤ 41 * lg (joint (i-1)) := by
    rcases le_total (lg B) (lg (joint (i-1))) with h1|h1
    · rwa [max_eq_right h1,heq] at hh
    rw [max_eq_left h1] at hh
    linarith
  have hwne : c ≠ joint (i-1) := by
    intro he
    have hh' := h.small (he.symm ▸ hw)
    rw [← he] at hw'
    linarith
  obtain ⟨v,hv⟩ := h.div hw hd hne
  have hv' : 2 ≤ v := by
    have := h.big
    by_contra! hl
    rcases (show v = 0 ∨ v = 1 by omega) with h0|h1
    · rw [h0,mul_zero] at hv; omega
    rw [h1,mul_one] at hv; contradiction
  have hy := h.factor hf (show v ∣ c by rw [hv]; exact dvd_mul_left _ _) hv'
  have hlg := congrArg lg hv
  rw [lg_prod hw.pos (by omega)] at hlg
  have hface : lg p + lg v ≤ lg (incoming i) := by
    rw [← lg_prod h.prime.pos (by omega)]
    apply lg_le (Nat.mul_pos h.prime.pos (by omega))
    unfold incoming
    rw [h.eq,hv,mul_left_comm p,face_mul hw.pos]
    exact le_max_right _ _
  have hpos := lg_pos (show 1 < v by omega)
  rcases le_total (lg B) (lg v) with h1|h1
  · rw [max_eq_right h1] at hy
    constructor <;> linarith
  rw [max_eq_left h1] at hy
  constructor <;> linarith

lemma BadTerm.shrink (h : BadTerm p i c) (hf : FastControl B) (hb : B^10 ≤ p) :
    lg (a (i+1)) < lg (a i) := by
  obtain ⟨hp,hc,hsize,heq⟩ := h.sizes
  have hB := (lg_bound hf.1 hb).2
  have hh := h.square hf hb
  have ht := h.factor hf (dvd_refl c) h.big
  rcases le_total (lg p) (lg c) with h1|h1
  · rw [max_eq_right h1] at hh
    linarith
  rw [max_eq_left h1] at hh
  rcases le_total (lg B) (lg c) with h2|h2
  · rw [max_eq_right h2] at ht; linarith
  rw [max_eq_left h2] at ht; linarith

lemma BadTerm.no_out (h : BadTerm p i c) (hf : FastControl B) (hb : B^10 ≤ p) :
    ¬p ∣ a (i+1) := by
  intro hd
  have hi := h.late
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  by_cases hw : joint (i-1) = p
  · have hw' := (joint_spec (by omega : 2 ≤ i-1)).2.2.1
    rw [hw] at hw'
    have hh := later_ge (by omega : 2 ≤ i-1) (by omega : i-1+1 ≤ i+1) h.prime hw' hd
    rw [Nat.sub_add_cancel (by omega)] at hh
    have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
    exact (h.shrink hf hb).not_ge (lg_le (by omega) hh)
  exact (h.before hf hb hw).1.not_ge (lg_le h.prime.pos (Nat.le_of_dvd (by omega) hd))

lemma BadTerm.lower (h : BadTerm p i c) : lg p ≤ lg (incoming i) := by
  have hi := h.late
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  obtain ⟨hw,hd⟩ := entering hi
  exact lg_le h.prime.pos (prime_le_face (by omega) hw hd h.prime
    (by rw [h.eq]; exact dvd_mul_right _ _))

lemma BadTerm.out_size (h : BadTerm p i c) (hf : FastControl B) (hb : B^10 ≤ p)
    (hc : lg c ≤ lg (incoming i)) :
    24 * lg (joint i) ≤ 17 * lg (incoming i) := by
  have hi := h.late
  have hp := h.lower
  have hB := (lg_bound hf.1 hb).2
  have hs := joint_spec (by omega : 2 ≤ i)
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hz := lg_le hs.2.1.pos (Nat.le_of_dvd (by omega) hs.2.2.2)
  have hpos := h.sizes.1
  by_cases he : c = joint i
  · have hl := h.small (he.symm ▸ hs.2.1)
    rw [he] at hl
    linarith
  have hne : joint i ≠ p := by
    intro he'
    exact h.no_out hf hb (he' ▸ hs.2.2.2)
  obtain ⟨v,hv⟩ := h.div hs.2.1 hs.2.2.1 hne
  have hv' : 2 ≤ v := by
    have := h.big
    by_contra! hl
    rcases (show v = 0 ∨ v = 1 by omega) with h0|h1
    · rw [h0,mul_zero] at hv; omega
    rw [h1,mul_one] at hv; contradiction
  have hvd := h.factor hf (show v ∣ c by rw [hv]; exact dvd_mul_left _ _) hv'
  have hlg := congrArg lg hv
  rw [lg_prod hs.2.1.pos (by omega)] at hlg
  rcases le_total (lg B) (lg v) with h1|h1
  · rw [max_eq_right h1] at hvd; linarith
  rw [max_eq_left h1] at hvd; linarith

lemma BadTerm.drop (h : BadTerm p i c) (hf : FastControl B) (hb : B^10 ≤ p) :
    margin ≤ fall i := by
  have hi := h.late
  have hp := h.lower
  have hpos := h.sizes.1
  have hB := (lg_bound hf.1 hb).2
  have hx := incoming_bounds hi
  have hy := incoming_bounds (by omega : 3 ≤ i+1)
  apply le_max_of_le_left
  apply margin_le hx.1 hy.1
  by_cases he : joint (i-1) = p
  · have hc : lg c ≤ lg (incoming i) := by
      have := h.big
      unfold incoming
      rw [he,h.eq,face_mul h.prime.pos]
      exact lg_le (by omega) (le_max_right _ _)
    have hz := h.out_size hf hb hc
    have hs := joint_spec (by omega : 2 ≤ i)
    have hs' := hf.2 i hs.1 _ hs.2.1.two_le hs.2.2.1
    have hh := (h.square hf hb).trans (mul_le_mul_of_nonneg_left
      (max_le hp hc) (by norm_num))
    obtain ⟨u,hu⟩ := hs.2.2.2
    have hu0 : 0 < u := by
      have := hy.1.trans_le hy.2.1
      by_contra! hle
      rw [show u = 0 by omega,mul_zero] at hu
      omega
    have hlg := congrArg lg hu
    rw [lg_prod hs.2.1.pos hu0] at hlg
    rw [incoming_next,hu,face_mul hs.2.1.pos]
    rcases le_total u (joint i) with h1|h1
    · rwa [max_eq_left h1]
    rw [max_eq_right h1]
    have hz' := lg_pos hs.2.1.one_lt
    rcases le_total (lg B) (lg (joint i)) with h2|h2
    · rw [max_eq_right h2] at hs'; linarith
    rw [max_eq_left h2] at hs'; linarith
  have hle := lg_le (by omega : 0 < incoming (i+1)) hy.2.1
  linarith [(h.before hf hb he).2]


lemma BadTerm.double (h : BadTerm p i c) (hq : q.Prime) (hd : q ∣ a i)
    (hlt : p < q) (hf : FastControl B) (hb : B^10 ≤ p) :
    2 * margin ≤ fall i := by
  have hi := h.late
  have hp := h.lower
  have hB := (lg_bound hf.1 hb).2
  obtain ⟨hpos,hc,hsize,heq⟩ := h.sizes
  have hl := lg_lt h.prime.pos hlt
  obtain ⟨t,ht⟩ := h.div hq hd hlt.ne'
  have ht' : 2 ≤ t := by
    have := h.big
    by_contra! hle
    rcases (show t = 0 ∨ t = 1 by omega) with h0|h1
    · rw [h0,mul_zero] at ht; omega
    rw [h1,mul_one] at ht
    have hs := h.small (ht.symm ▸ hq)
    rw [ht] at hs
    linarith
  have ht'' := h.factor hf (show t ∣ c by rw [ht]; exact dvd_mul_left _ _) ht'
  have hlg := congrArg lg ht
  rw [lg_prod hq.pos (by omega)] at hlg
  have hy := incoming_bounds (by omega : 3 ≤ i+1)
  have hlt' : lg (a (i+1)) < lg p := by
    rcases le_total (lg B) (lg t) with h1|h1
    · rw [max_eq_right h1] at ht''; linarith
    rw [max_eq_left h1] at ht''; linarith
  have hs := joint_spec (by omega : 2 ≤ i)
  have hz := hs.2.1
  have hzy := Nat.le_of_dvd (by omega : 0 < a (i+1)) hs.2.2.2
  have hzp := hzy.trans_lt (lt_of_lg h.prime.pos hlt')
  have hzd := h.div hz hs.2.2.1 hzp.ne
  rw [ht] at hzd
  have hzt := (hz.dvd_mul.mp hzd).resolve_left (fun hh =>
    (hzp.trans hlt).ne ((Nat.prime_dvd_prime_iff_eq hz hq).mp hh))
  have hzt' := lg_le hz.pos (Nat.le_of_dvd (by omega) hzt)
  have hx := incoming_bounds hi
  have hxx := lg_le (by omega : 0 < a i) hx.2.2
  rw [lg_pow] at hxx
  norm_num at hxx
  apply le_max_of_le_left
  apply double_margin_le hx.1 hy.1
  have hs' := hf.2 i hs.1 _ hz.two_le hs.2.2.1
  obtain ⟨u,hu⟩ := hs.2.2.2
  have hu0 : 0 < u := by
    by_contra! hle
    rw [show u = 0 by omega,mul_zero] at hu
    omega
  have hlg' := congrArg lg hu
  rw [lg_prod hz.pos hu0] at hlg'
  rw [incoming_next,hu,face_mul hz.pos]
  rcases le_total u (joint i) with h1|h1
  · rw [max_eq_left h1]; linarith
  rw [max_eq_right h1]
  have hz' := lg_pos hz.one_lt
  rcases le_total (lg B) (lg (joint i)) with h2|h2
  · rw [max_eq_right h2] at hs'; linarith
  rw [max_eq_left h2] at hs'; linarith

#print axioms BadTerm.drop
#print axioms BadTerm.double

