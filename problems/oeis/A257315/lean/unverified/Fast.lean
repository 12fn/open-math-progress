import Outer
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

noncomputable def lg (x : ℕ) : ℝ := Real.log (x:ℝ)

lemma lg_pos (h : 1 < x) : 0 < lg x := Real.log_pos (by exact_mod_cast h)

lemma lg_le (h : 0 < x) (h' : x ≤ y) : lg x ≤ lg y :=
  Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast h')

lemma lg_lt (h : 0 < x) (h' : x < y) : lg x < lg y :=
  Real.log_lt_log (by exact_mod_cast h) (by exact_mod_cast h')

lemma lt_of_lg (h : 0 < y) (h' : lg x < lg y) : x < y :=
  lt_of_not_ge (fun hle => h'.not_ge (lg_le h hle))

lemma le_of_lg (h : 0 < y) (h' : lg x ≤ lg y) : x ≤ y :=
  le_of_not_gt (fun hlt => h'.not_gt (lg_lt h hlt))

lemma lg_prod (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x + lg y := by
  unfold lg
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]

lemma lg_pow (x k : ℕ) : lg (x^k) = k * lg x := by
  unfold lg
  rw [Nat.cast_pow,Real.log_pow]

lemma lg_pow_le (hx : 0 < x) (h : x^i ≤ y^j) : i * lg x ≤ j * lg y := by
  rw [← lg_pow,← lg_pow]
  exact lg_le (pow_pos hx _) h

def FastGaps (b : ℕ) : Prop :=
  ∀ D, ∃ p > D, p.Prime ∧ Odd p ∧ ∀ t : ℕ, t.Prime → p ∣ t+32 →
    Small b (t+32) → p^41 < (t+32)^17

def FastControl (B : ℕ) : Prop :=
  35 ≤ B ∧ ∀ i ≥ 2, ∀ t ≥ 2, t ∣ a i → 17 * lg (a (i+1)) ≤ 41 * max (lg B) (lg t)

lemma fast_of_no_gap {b : ℕ} (hn : ¬Perm) (hg : ¬FastGaps b) :
    ∃ B, FastControl B := by
  unfold FastGaps at hg
  push Not at hg
  obtain ⟨D,hD⟩ := hg
  obtain ⟨M,hM⟩ := small_factor_bound hn b
  obtain ⟨N,hN,ht⟩ := tail hn (max D M)
  refine ⟨max 35 (L N).sum,le_max_left _ _,fun i hi t ht2 htd => ?_⟩
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  rcases lt_or_ge i N with h|h
  · have hs := List.le_sum_of_mem ((mem_L_iff_exists_a N (a (i+1))).mpr
      ⟨i+1,by omega,by omega,rfl⟩)
    have hle := (lg_le (by omega : 0 < a (i+1)) (hs.trans (le_max_right 35 _))).trans
      (le_max_left _ (lg t))
    linarith [lg_pos (by omega : 1 < a (i+1))]
  have hp := Nat.minFac_prime (by omega : t ≠ 1)
  have hd := (Nat.minFac_dvd _).trans htd
  have hp' := (ht _ h).trans_le (Nat.minFac_le_of_dvd hp.two_le hd)
  obtain ⟨q,hq,hqd,hsm,hpow⟩ := hD t.minFac (by omega) hp
    ((a_odd_and_ge_35 hi).1.of_dvd_nat hd)
  have hcl := clear_departure hM hi hp hd (by omega)
  have hlt := lt_of_not_ge (fun hle => hcl q hq hqd hle hsm)
  have hle := lg_pow_le (by omega : 0 < a (i+1))
    ((Nat.pow_le_pow_left hlt.le _).trans hpow)
  norm_num at hle
  exact hle.trans (mul_le_mul_of_nonneg_left
    ((lg_le hp.pos (Nat.minFac_le (by omega))).trans (le_max_right _ _)) (by norm_num))


lemma FastControl.big (h : FastControl B) (hi : 2 ≤ i) (hp : B ≤ p)
    (hd : p ∣ a i) : 17 * lg (a (i+1)) ≤ 41 * lg p := by
  have hb := h.1
  have ht := h.2 i hi p (by omega) hd
  rwa [max_eq_right (lg_le (by omega) hp)] at ht

lemma lg_bound (hb : 35 ≤ B) (hp : B^10 ≤ p) :
    B ≤ p ∧ 10 * lg B ≤ lg p := by
  have h := lg_le (by positivity : 0 < B^10) hp
  rw [lg_pow] at h
  norm_num at h
  exact ⟨(Nat.le_self_pow (by decide : 10 ≠ 0) _).trans hp,h⟩

noncomputable def margin : ℝ := Real.log (24:ℝ) - Real.log (17:ℝ)

lemma margin_pos : 0 < margin := sub_pos.mpr
  (Real.log_lt_log (by norm_num) (by norm_num))

lemma margin_le (hx : 1 < x) (hy : 1 < y)
    (h : 24 * lg y ≤ 17 * lg x) : margin ≤ height x - height y := by
  have hh := Real.log_le_log (by have := lg_pos hy; positivity) h
  rw [Real.log_mul (by norm_num) (lg_pos hy).ne',
    Real.log_mul (by norm_num) (lg_pos hx).ne'] at hh
  change _ ≤ Real.log (lg x) - Real.log (lg y)
  unfold margin
  linarith

lemma double_margin_le (hx : 1 < x) (hy : 1 < y)
    (h : 24^2 * lg y ≤ 17^2 * lg x) : 2 * margin ≤ height x - height y := by
  have hh := Real.log_le_log (by have := lg_pos hy; positivity) h
  rw [Real.log_mul (by norm_num) (lg_pos hy).ne',
    Real.log_mul (by norm_num) (lg_pos hx).ne',Real.log_pow,Real.log_pow] at hh
  norm_num at hh
  change _ ≤ Real.log (lg x) - Real.log (lg y)
  unfold margin
  linarith

lemma margin_upper (hx : 1 < x) (hy : 1 < y)
    (h : 17 * lg y ≤ 24 * lg x) : height y - height x ≤ margin := by
  have hh := Real.log_le_log (by have := lg_pos hy; positivity) h
  rw [Real.log_mul (by norm_num) (lg_pos hy).ne',
    Real.log_mul (by norm_num) (lg_pos hx).ne'] at hh
  change Real.log (lg y) - Real.log (lg x) ≤ _
  unfold margin
  linarith


lemma FastControl.no_switch (h : FastControl B) (hi : 3 ≤ i) (hg : 0 < climb i)
    (hb : B^10 ≤ joint i) : ¬Switch i := by
  intro hs
  obtain ⟨_,t,ht,he,hlt,_⟩ := switch_shape hi hs
  obtain ⟨hinc,hy,hbig,_⟩ := climb_spec hi hg
  have hi2 : 2 ≤ i := by omega
  have hp := joint_spec hi2
  have hpp := hp.2.1.pos
  have hhigh : joint i^2*t < a (i+1) := by
    rw [hy,pow_two,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (hlt.trans_lt hinc) hpp
  have htd : t ∣ a i := by rw [he]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hbd := lg_bound h.1 hb
  have hp' := h.big hi2 hbd.1 hp.2.2.1
  have ht' := h.2 i hi2 t ht htd
  have hx := lg_lt (by positivity : 0 < joint i^2*t) hhigh
  rw [lg_prod (by positivity) (by omega),lg_pow] at hx
  norm_num at hx
  have hB := h.1
  have hh := hbd.2
  have hp0 := lg_pos hp.2.1.one_lt
  rcases le_total (lg t) (lg B) with h1|h1
  · rw [max_eq_left h1] at ht'
    have h3 := lg_pos (by omega : 1 < t)
    linarith
  rw [max_eq_right h1] at ht'
  linarith

lemma FastControl.top (h : FastControl B) (hi : 3 ≤ i) (hg : 0 < climb i)
    (hb : B ≤ joint i) :
    17 * lg (incoming (i+1)) ≤ 24 * lg (joint i) := by
  have hs := joint_spec (by omega : 2 ≤ i)
  have hx := h.big hs.1 hb hs.2.2.1
  have hi' := (incoming_bounds (by omega : 3 ≤ i+1)).1
  rw [(climb_spec hi hg).2.1,lg_prod hs.2.1.pos (by omega)] at hx
  linarith


lemma FastControl.peak (h : FastControl B) (hi : 3 ≤ i) (hg : 0 < climb i)
    (hb : B^10 ≤ joint i) : climb i ≤ margin := by
  have hp := (joint_spec (by omega : 2 ≤ i)).2.1
  have ht := margin_upper hp.one_lt (incoming_bounds (by omega : 3 ≤ i+1)).1
    (h.top hi hg (lg_bound h.1 hb).1)
  have hh := height_mono hp.one_lt (joint_le_incoming hi)
  rw [(climb_spec hi hg).2.2.2]
  linarith

lemma FastControl.sum_climbs (h : FastControl B) (hb : B^10 ≤ p)
    (S : Finset ℕ) (hh : ∀ i ∈ S, 3 ≤ i ∧ 0 < climb i ∧ joint i = p) :
    ∑ i ∈ S, climb i ≤ margin := by
  classical
  rcases S.eq_empty_or_nonempty with h0|hne
  · rw [h0,Finset.sum_empty]; exact margin_pos.le
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S (fun i => incoming (i+1)) hne
  obtain ⟨hj3,hgj,he⟩ := hh _ hj
  have hpr := (joint_spec (by omega : 2 ≤ j)).2.1
  subst p
  have hcl := (joint_le_incoming hj3).trans (climb_spec hj3 hgj).1.le
  have htop := margin_upper hpr.one_lt (incoming_bounds (by omega : 3 ≤ j+1)).1
    (h.top hj3 hgj (lg_bound h.1 hb).1)
  let T := S.filter (fun i => 0 < horizontal i)
  have ht := horizontal_total_aux T hpr hcl (by
    intro i hi
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    exact ⟨(hh _ hi).1,(hh _ hi).2.2,hmax i hi,hg⟩)
  have hsum : ∑ i ∈ T, horizontal i = ∑ i ∈ S, horizontal i :=
    Finset.sum_filter_of_ne (fun i _ h => lt_of_le_of_ne (le_max_right _ _) (Ne.symm h))
  apply le_trans _ (ht.trans htop)
  rw [hsum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hi3,hg,he⟩ := hh i hi
  have hs := h.no_switch hi3 hg (by rwa [he])
  have hpr' := (joint_spec (by omega : 2 ≤ i)).2.1
  have hle := height_mono (hpr'.one_lt.trans_le (face_lo _ _)) (le_of_not_gt hs)
  exact max_le_max (sub_le_sub le_rfl hle) le_rfl

#print axioms FastControl.sum_climbs

