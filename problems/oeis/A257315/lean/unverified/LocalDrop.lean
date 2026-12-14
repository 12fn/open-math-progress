import Below
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}

lemma BadTerm.factor_local (h : BadTerm p i c) (hf : FastAt B i) (hd : t ∣ c) (ht : 2 ≤ t) :
    17 * lg (a (i+1)) ≤ 41 * max (lg B) (lg t) :=
  hf.2 _ ht
    (hd.trans (by rw [h.eq]; exact dvd_mul_left _ _))

lemma BadTerm.square_local (h : BadTerm p i c) (hf : FastAt B i) (hb : B^10 ≤ p) :
    34 * lg (a (i+1)) ≤ 41 * max (lg p) (lg c) := by
  obtain ⟨hp,_,_,_⟩ := h.sizes
  have hB := (lg_bound hf.1 hb).2
  have hc := h.big
  rcases h.bad with hcomp|hs
  · have hpr := Nat.minFac_prime (by omega : c ≠ 1)
    have hpow := lg_pow_le hpr.pos (show c.minFac^2 ≤ c^1 by
      rw [pow_one]; exact Nat.minFac_sq_le_self (by omega) hcomp)
    norm_num at hpow
    have ht := h.factor_local hf (Nat.minFac_dvd _) hpr.two_le
    rcases le_total (lg B) (lg c.minFac) with h1|h1
    · rw [max_eq_right h1] at ht; linarith [le_max_right (lg p) (lg c)]
    rw [max_eq_left h1] at ht; linarith [le_max_left (lg p) (lg c)]
  have hpow := lg_pow_le (by omega : 0 < c) (show c^2 ≤ p^1 by rwa [pow_one])
  norm_num at hpow
  have ht := h.factor_local hf (dvd_refl _) hc
  rcases le_total (lg B) (lg c) with h1|h1
  · rw [max_eq_right h1] at ht; linarith [le_max_left (lg p) (lg c)]
  rw [max_eq_left h1] at ht; linarith [le_max_left (lg p) (lg c)]

lemma BadTerm.before_local (h : BadTerm p i c) (hf : FastPair B i) (hb : B^10 ≤ p)
    (hne : joint (i-1) ≠ p) :
    lg (a (i+1)) < lg p ∧ 24 * lg (a (i+1)) ≤ 17 * lg (incoming i) := by
  have hi := h.late
  have hs := joint_spec (by omega : 2 ≤ i-1)
  obtain ⟨hw,hd⟩ := entering hi
  obtain ⟨hp,hc,hsize,heq⟩ := h.sizes
  have hB := (lg_bound hf.2.1 hb).2
  have hh := hf.1.2 _ hw.two_le hs.2.2.1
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
  have hy := h.factor_local hf.2 (show v ∣ c by rw [hv]; exact dvd_mul_left _ _) hv'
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

lemma BadTerm.shrink_local (h : BadTerm p i c) (hf : FastAt B i) (hb : B^10 ≤ p) :
    lg (a (i+1)) < lg (a i) := by
  obtain ⟨hp,hc,hsize,heq⟩ := h.sizes
  have hB := (lg_bound hf.1 hb).2
  have hh := h.square_local hf hb
  have ht := h.factor_local hf (dvd_refl c) h.big
  rcases le_total (lg p) (lg c) with h1|h1
  · rw [max_eq_right h1] at hh
    linarith
  rw [max_eq_left h1] at hh
  rcases le_total (lg B) (lg c) with h2|h2
  · rw [max_eq_right h2] at ht; linarith
  rw [max_eq_left h2] at ht; linarith

lemma BadTerm.no_out_local (h : BadTerm p i c) (hf : FastPair B i) (hb : B^10 ≤ p) :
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
    exact (h.shrink_local hf.2 hb).not_ge (lg_le (by omega) hh)
  exact (h.before_local hf hb hw).1.not_ge (lg_le h.prime.pos (Nat.le_of_dvd (by omega) hd))

lemma LogWindow.fast_down_local (h : LogWindow B J H) (hf : FastAt B i)
    (hi : 3 ≤ i) (hm : Mark J i) (hz : lg (joint i) ≤ J)
    (hy : 34 * lg (a (i+1)) ≤ 41 * H) : MarkDown J i := by
  apply MarkDown.of_bound hi hm
  have hs := joint_spec (by omega : 2 ≤ i)
  have hh := hf.2 _ hs.2.1.two_le hs.2.2.1
  have hpos := lg_pos hs.2.1.one_lt
  obtain ⟨c,hc⟩ := hs.2.2.2
  have hc0 : 0 < c := by
    have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
    by_contra! hle
    rw [show c = 0 by omega,mul_zero] at hc
    omega
  have he := congrArg lg hc
  rw [lg_prod hs.2.1.pos hc0] at he
  rw [incoming_next,hc,face_mul hs.2.1.pos]
  rcases le_total c (joint i) with h1|h1
  · rwa [max_eq_left h1]
  rw [max_eq_right h1]
  obtain ⟨_,_,_,_,_⟩ := h
  rcases le_total (lg B) (lg (joint i)) with h1|h1
  · rw [max_eq_right h1] at hh; linarith
  rw [max_eq_left h1] at hh; linarith

lemma LogWindow.bad_down_local (h : LogWindow B J H) (hf : FastPair B i)
    (ht : BadTerm p i c) (hp : J < lg p) (hp' : lg p ≤ H)
    (hc : c ≤ p) : MarkDown J i := by
  have hB := hf.2.1
  have hb : B^10 ≤ p := by
    apply le_of_lg ht.prime.pos
    rw [lg_pow]
    norm_num
    exact h.base.trans hp.le
  have hc' := ht.big
  have hcl := lg_le (by omega : 0 < c) hc
  have hm : Mark J i := ⟨p,ht.prime,by rw [ht.eq]; exact dvd_mul_right _ _,hp⟩
  have hsq := ht.square_local hf.2 hb
  rw [max_eq_left hcl] at hsq
  apply h.fast_down_local hf.2 ht.late hm _ (by linarith)
  have hi := ht.late
  have hs := joint_spec (by omega : 2 ≤ i)
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hz := lg_le hs.2.1.pos (Nat.le_of_dvd (by omega) hs.2.2.2)
  obtain ⟨_,_,_,_,_⟩ := h
  by_cases he : c = joint i
  · have hl := ht.small (he.symm ▸ hs.2.1)
    rw [he] at hl
    linarith
  have hne : joint i ≠ p := by
    intro he'
    exact ht.no_out_local hf hb (he' ▸ hs.2.2.2)
  obtain ⟨v,hv⟩ := ht.div hs.2.1 hs.2.2.1 hne
  have hv' : 2 ≤ v := by
    by_contra! hl
    rcases (show v = 0 ∨ v = 1 by omega) with h0|h1
    · rw [h0,mul_zero] at hv; omega
    rw [h1,mul_one] at hv; contradiction
  have hvd := ht.factor_local hf.2 (show v ∣ c by rw [hv]; exact dvd_mul_left _ _) hv'
  have hlg := congrArg lg hv
  rw [lg_prod hs.2.1.pos (by omega)] at hlg
  rcases le_total (lg B) (lg v) with h1|h1
  · rw [max_eq_right h1] at hvd; linarith
  rw [max_eq_left h1] at hvd; linarith

#print axioms LogWindow.bad_down_local
