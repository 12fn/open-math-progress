import Local

noncomputable section
namespace AK
open Set Real

def ratio (L : Law) (a b : ℝ) := (L.f b - L.f a) / (exactF b - exactF a)
def err (L : Law) (a b : ℝ) := 100 * |ratio L a b - 1|

lemma wpos (t : ℝ) : 0 < weight t := by unfold weight; positivity
lemma inc {a b : ℝ} (h : a < b) : 0 < exactF b - exactF a := by
  have hm : StrictMono exactF := strictMono_of_deriv_pos fun t => by
    rw [(exactD t).deriv]
    exact wpos t
  exact sub_pos.mpr (hm h)

lemma middle (L : Law) {a b : ℝ} (h : a < b) :
    ∃ u ∈ Ioo a b, ratio L a b = L.r (u^6) := by
  obtain ⟨u,hu,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope L.f
    (fun t => L.r (t^6)*weight t) h (fun t _ => (fd L t).continuousAt.continuousWithinAt)
    (fun t _ => fd L t) exactF weight (fun t _ => (exactD t).continuousAt.continuousWithinAt)
    (fun t _ => exactD t)
  refine ⟨u,hu,(div_eq_iff (inc h).ne').mpr ?_⟩
  apply mul_right_cancel₀ (wpos u).ne'
  rw [← e]
  ring

lemma sandwich {L : Law} {a b c : ℝ} (ab : a < b) (bc : b < c)
    (h : ratio L a b < ratio L b c) :
    ratio L a b < ratio L a c ∧ ratio L a c < ratio L b c := by
  unfold ratio at *
  rw [div_lt_div_iff₀ (inc ab) (inc bc)] at h
  rw [div_lt_div_iff₀ (inc ab) (inc (ab.trans bc)),
      div_lt_div_iff₀ (inc (ab.trans bc)) (inc bc)]
  constructor <;> linarith

lemma adjacent {L : Law} {a b c k : ℝ} (ha : 0 ≤ a) (hk : k ≤ a^6) (ab : a < b) (bc : b < c)
    (mono : StrictMonoOn L.r (Ici k)) :
    ratio L a b < ratio L a c ∧ ratio L a c < ratio L b c := by
  apply sandwich ab bc
  obtain ⟨u,hu,eu⟩ := middle L ab
  obtain ⟨v,hv,ev⟩ := middle L bc
  rw [eu,ev]
  have au := pow_le_pow_left₀ ha hu.1.le 6
  have uv := pow_lt_pow_left₀ (hu.2.trans hv.1) (ha.trans hu.1.le) (by decide : 6 ≠ 0)
  exact mono (hk.trans au) (hk.trans (au.trans uv.le)) uv

theorem shift {L : Law} {a b c d k : ℝ} (ha : 0 ≤ a) (hk : k ≤ a^6)
    (ab : a < b) (cd : c < d) (ac : a ≤ c) (bd : b ≤ d) (one : a < c ∨ b < d)
    (mono : StrictMonoOn L.r (Ici k)) : ratio L a b < ratio L c d := by
  rcases ac.eq_or_lt with h|h
  · subst c
    exact (adjacent ha hk ab (one.resolve_left (lt_irrefl _)) mono).1
  have last := (adjacent ha hk h cd mono).2
  rcases bd.eq_or_lt with g|g
  · subst d; exact last
  exact (adjacent ha hk ab g mono).1.trans last

lemma over {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) : 1 < ratio E a b := by
  obtain ⟨u,hu,e⟩ := middle E ab
  have pos := ha.trans_lt hu.1
  rw [e, ← start]
  exact exactMono (by norm_num) (by change 0 ≤ u^6; positivity) (by positivity)

theorem exact_shift {a b c d : ℝ} (ha : 0 ≤ a)
    (ab : a < b) (cd : c < d) (ac : a ≤ c) (bd : b ≤ d) (one : a < c ∨ b < d) :
    err E a b < err E c d := by
  have h := shift ha (by positivity : 0 ≤ a^6) ab cd ac bd one exactMono
  unfold err
  rw [abs_of_pos (sub_pos.mpr (over ha ab)),abs_of_pos (sub_pos.mpr (over (ha.trans ac) cd))]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (by norm_num)

theorem exact_bounds {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) :
    100*(E.r (a^6)-1) < err E a b ∧ err E a b < 100*(E.r (b^6)-1) := by
  unfold err
  rw [abs_of_pos (sub_pos.mpr (over ha ab))]
  obtain ⟨u,hu,e⟩ := middle E ab
  rw [e]
  have h : ∀ x : ℝ, x^6 ∈ Ici (0:ℝ) := fun x => by change 0 ≤ x^6; positivity
  have l := exactMono (h a) (h u) (pow_lt_pow_left₀ hu.1 ha (by decide))
  have r := exactMono (h u) (h b) (pow_lt_pow_left₀ hu.2 (ha.trans hu.1.le) (by decide))
  constructor <;> linarith

theorem printed_reverse {a b c d : ℝ} (ha : 0 ≤ a) (hk : 1 ≤ a^6) (hd : d^6 ≤ 11/10)
    (ab : a < b) (cd : c < d) (ac : a ≤ c) (bd : b ≤ d) (one : a < c ∨ b < d) :
    err P c d < err P a b := by
  have h := shift ha hk ab cd ac bd one printedMono
  obtain ⟨v,hv,e⟩ := middle P cd
  have hv1 := hk.trans (pow_le_pow_left₀ ha (ac.trans hv.1.le) 6)
  have hv2 := (pow_le_pow_left₀ (ha.trans (ac.trans hv.1.le)) hv.2.le 6).trans hd
  have lt : ratio P c d < 1 := by
    rw [e]
    exact lt_of_le_of_lt (printedMono.monotoneOn hv1 (hv1.trans hv2) hv2) printedBelow
  unfold err
  rw [abs_of_neg (sub_neg.mpr lt), abs_of_neg (sub_neg.mpr (h.trans lt))]
  linarith

end AK
