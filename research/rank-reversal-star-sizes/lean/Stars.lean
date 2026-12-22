import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Stars

def d (k t : ℝ) := t-k+1
def Y (k t : ℝ) := t * (t - k / d k t) - 1
def X (k t : ℝ) := (Y k t ^ 2 - 1) / t
def R (v : ℝ) := 1 - v / (v^2-1)
def S (k t : ℝ) := t^2 * R (Y k t)

variable {k t u l s T : ℝ}

lemma dp (ht : k < t) : 0 < d k t := by unfold d; linarith
lemma dmono (h : t < u) : d k t < d k u := by unfold d; linarith

lemma yid (ht : k < t) : (Y k t + 1)* d k t = (t-k)*t*(t+1) := by
  have := dp ht
  unfold Y
  field_simp
  unfold d
  ring

lemma ym (hk : 1 ≤ k) (ht : k < t) (h : t < u) : Y k t < Y k u := by
  have kp : 0 < k := by linarith
  have dt := dp ht
  have du := dp (ht.trans h)
  have a : k / d k u < k / d k t := div_lt_div_of_pos_left kp dt (dmono h)
  have b : k / d k t < k := (div_lt_iff₀ dt).mpr (by unfold d; nlinarith)
  unfold Y
  have q := mul_lt_mul_of_pos_right h (show 0 < t-k/d k t by linarith)
  nlinarith [mul_lt_mul_of_pos_left a (show 0 < u by linarith)]

lemma xm (hk : 1 ≤ k) (ht : k < t) (h : t < u) (hy : 1 < Y k t) :
    X k t < X k u := by
  have kp : 0 < k := by linarith
  have tp := kp.trans ht
  have up := tp.trans h
  have dt := dp ht
  have a : k / d k u < k / d k t := div_lt_div_of_pos_left kp dt (dmono h)
  have b : 2/u < 2/t := div_lt_div_of_pos_left (by norm_num) tp h
  have c : (Y k t - 1)/t < (Y k u - 1)/u := by
    unfold Y
    rw [show t*(t-k/d k t)-1-1=t*(t-k/d k t)-2 by ring,
        show u*(u-k/d k u)-1-1=u*(u-k/d k u)-2 by ring,
        sub_div,sub_div,mul_div_cancel_left₀ _ tp.ne',mul_div_cancel_left₀ _ up.ne']
    linarith
  have eq (z : ℝ) : X k z = (Y k z - 1)/z * (Y k z + 1) := by
    unfold X
    ring
  rw [eq,eq]
  have y := ym hk ht h
  exact (mul_lt_mul_of_pos_right c (show 0 < Y k t + 1 by linarith)).trans
    (mul_lt_mul_of_pos_left (by linarith) ((div_pos (by linarith) tp).trans c))

lemma rm {v w : ℝ} (hv : 1 < v) (h : v < w) : R v < R w := by
  have vp : 0 < v^2-1 := by nlinarith
  have wp : 0 < w^2-1 := by nlinarith
  unfold R
  apply sub_lt_sub_left
  rw [div_lt_div_iff₀ wp vp]
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < v*w+1 by nlinarith)]

lemma sm (hk : 1 ≤ k) (ht : k < t) (h : t < u) (hy : 1 < Y k t)
    (hs : 0 ≤ S k t ∨ 0 ≤ S k u) : S k t < S k u := by
  have tp : 0 < t := by linarith
  have up : 0 < u := by linarith
  have a := rm hy (ym hk ht h)
  unfold S at *
  by_cases r : 0 ≤ R (Y k t)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show t^2 ≤ u^2 by nlinarith) r)
      (mul_lt_mul_of_pos_left a (by positivity))
  · have b := mul_neg_of_pos_of_neg (show 0 < t^2 by positivity) (lt_of_not_ge r)
    exact lt_of_lt_of_le b (hs.resolve_left (not_le.mpr b))

lemma compare (hk : 1 ≤ k) (ht : k < t) (hu : k < u)
    (hy : 1 < Y k t) (hz : 1 < Y k u)
    (hs : 0 ≤ S k t ∨ 0 ≤ S k u) :
    (S k t < S k u ↔ t < u) ∧ (X k t < X k u ↔ t < u) := by
  constructor
  · refine ⟨fun h => ?_, fun h => sm hk ht h hy hs⟩
    rcases lt_trichotomy t u with a|rfl|a
    · exact a
    · exact False.elim (lt_irrefl _ h)
    · exact False.elim ((sm hk hu a hz hs.symm).not_ge h.le)
  · refine ⟨fun h => ?_, fun h => xm hk ht h hy⟩
    rcases lt_trichotomy t u with a|rfl|a
    · exact a
    · exact False.elim (lt_irrefl _ h)
    · exact False.elim ((xm hk hu a hz).not_ge h.le)

theorem window (hk : 1 ≤ k) (ht : k < t) (hl : k < l) (hu : k < u)
    (hy : 1 < Y k t) (hlp : 1 < Y k l) (hup : 1 < Y k u)
    (low : X k l = 1 / d k l) (high : X k u = 1) (hs : 0 ≤ S k t) :
    (1/d k t < X k t ∧ X k t < 1) ↔ (S k l < S k t ∧ S k t < S k u) := by
  obtain ⟨a,b⟩ := compare hk hl ht hlp hy (Or.inr hs)
  obtain ⟨c,e⟩ := compare hk ht hu hy hup (Or.inl hs)
  rw [a,c,← e, high]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hn
    have le : 1/d k l ≤ 1/d k t :=
      div_le_div_of_nonneg_left zero_le_one (dp ht) (by unfold d; linarith)
    exact hn.not_gt (b.mp (low.trans_le le |>.trans_lt h))
  · exact (div_lt_div_of_pos_left zero_lt_one (dp hl) (dmono h)).trans
      (low ▸ b.mpr h)

lemma boundY (hk : 6 ≤ k) : k+1 < Y k (k+1/4) := by
  have h := yid (show k < k+1/4 by linarith)
  unfold d at h
  nlinarith [sq_nonneg (k-6)]

lemma price_bound (hk : 6 ≤ k) (hu : k < u) (hup : 1 < Y k u)
    (high : X k u = 1) : S k u < k^2-2*k-9/16 := by
  have up : 0 < u := by linarith
  unfold X at high
  rw [div_eq_iff up.ne',one_mul] at high
  have yh : 66/25 < Y k u := by nlinarith
  have small : u < k + 1/4 := by
    by_contra! h
    have hl : k < k+1/4 := by linarith
    have h1 := boundY hk
    have h2 : 1 < Y k (k+1/4) := by linarith
    have h3 : 1 < X k (k+1/4) := by
      unfold X
      rw [lt_div_iff₀ (show 0 < k+1/4 by linarith)]
      nlinarith
    rcases h.eq_or_lt with h|h
    · rw [← h] at high
      unfold X at h3
      rw [high,div_self (by linarith)] at h3
      exact lt_irrefl _ h3
    · have hm := xm (by linarith) hl h h2
      unfold X at hm
      rw [high,div_self up.ne'] at hm
      exact hm.not_ge h3.le
  have price : S k u = u^2-u*Y k u := by
    unfold S R
    rw [high]
    field_simp
  rw [price]
  nlinarith [mul_lt_mul_of_pos_left yh up]

theorem post (hk : 6 ≤ k) (ht : k < T)
    (bound : s < k^2-2*k-9/16)
    (eq : (Y k T - 1)*(T^2-s) = 2*T^2) :
    2*T/(T^2-s) < 1/d k T := by
  have tp : 0 < T := by linarith
  have gap : 0 < T^2-s := by nlinarith
  have small : T < k+1/4 := by
    by_contra! h
    have y : k+1 < Y k T := by
      rcases h.eq_or_lt with h|h
      · rw [← h]; exact boundY hk
      · exact (boundY hk).trans (ym (by linarith) (by linarith) h)
    have a := mul_lt_mul_of_pos_right y gap
    have b := mul_lt_mul_of_pos_left bound (show 0 < k by linarith)
    have c := mul_lt_mul_of_pos_left (show k^2 < T^2 by nlinarith) (show 0 < k-2 by linarith)
    linarith
  rw [div_lt_div_iff₀ gap (dp ht)]
  unfold d
  nlinarith [mul_pos (sub_pos.mpr small) (show 0 < T-k+9/4 by linarith)]

theorem reversal (hk : 6 ≤ k) (ht : k < t) (hl : k < l) (hu : k < u)
    (hy : 1 < Y k t) (hlp : 1 < Y k l) (hup : 1 < Y k u)
    (low : X k l = 1 / d k l) (high : X k u = 1) (hs : 0 ≤ s) (he : s = S k t)
    (hT : k < T) (eq : (Y k T - 1)*(T^2-s) = 2*T^2) :
    (1/d k t < X k t ∧ X k t < 1 ∧ 2*T/(T^2-s) < 1/d k T) ↔
      (S k l < s ∧ s < S k u) := by
  subst s
  have w := window (by linarith) ht hl hu hy hlp hup low high hs
  refine ⟨fun ⟨a,b,_⟩ => w.mp ⟨a,b⟩, fun h => ?_⟩
  exact ⟨(w.mpr h).1,(w.mpr h).2,post hk hT (h.2.trans (price_bound hk hu hup high)) eq⟩

def B (m : ℝ) := m^4-m^3-m/2
variable {m : ℝ}

lemma shift (hm : 6 ≤ m) (ht : m^2 < t) (hy : 1 < Y (m^2) t)
    (bot : t ≤ (Y (m^2) t ^ 2 - 1)*d (m^2) t)
    (top : Y (m^2) t ^ 2 - 1 ≤ t) :
    1 < (t-m^2)*m^3 ∧ (t-m^2)*m^3 < 5/4 := by
  have hk : 6 ≤ m^2 := by nlinarith
  have tp : 0 < t := by linarith
  have mp : 0 < m := by linarith
  have small : t < m^2+1/4 := by
    by_contra! h
    have hl : m^2 < m^2+1/4 := by linarith
    have h1 := boundY hk
    have h2 : 1 < Y (m^2) (m^2+1/4) := by linarith
    have h3 : 1 < X (m^2) (m^2+1/4) := by
      unfold X
      rw [lt_div_iff₀ (show 0 < m^2+1/4 by linarith)]
      nlinarith
    have h4 : X (m^2) t ≤ 1 := by
      unfold X
      rw [div_le_iff₀ tp]
      linarith
    rcases h.eq_or_lt with h|h
    · rw [← h] at h4; exact h3.not_ge h4
    · exact (h3.trans (xm (by linarith) hl h h2)).not_ge h4
  have yp : 0 < Y (m^2) t := by linarith
  have dp' : 1 < d (m^2) t := by unfold d; linarith
  have ylo : m < Y (m^2) t * d (m^2) t := by
    have a := mul_lt_mul_of_pos_left dp' (show 0 < Y (m^2) t ^ 2 * d (m^2) t by
      have : 0 < d (m^2) t := by linarith
      positivity)
    nlinarith [mul_pos yp (dp ht)]
  have yhi : Y (m^2) t < m+1/4 := by nlinarith
  have a := yid ht
  have b := sub_pos.mpr ht
  constructor
  · by_contra! h
    have c := mul_le_mul_of_nonneg_right h (show 0 ≤ m+1 by linarith)
    have e := mul_lt_mul_of_pos_left
      (show t*(t+1) < m^4+m^3 by
        nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg m)]) b
    linarith
  · have c := mul_lt_mul_of_pos_left
      (show t*(t+1) > m^4+(Y (m^2) t+1) by nlinarith) b
    unfold d at a
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h mp.le]

lemma upper_real (hm : 6 ≤ m) (hu : m^2 < u) (hup : 1 < Y (m^2) u)
    (high : X (m^2) u = 1) : B m < S (m^2) u := by
  have mp : 0 < m := by linarith
  have up : 0 < u := by nlinarith
  unfold X at high
  rw [div_eq_iff up.ne',one_mul] at high
  have price : S (m^2) u = u^2-u*Y (m^2) u := by
    unfold S R
    rw [high]
    field_simp
  have y : Y (m^2) u < u := by nlinarith
  have a := mul_lt_mul_of_pos_left y (sub_pos.mpr hu)
  have e := mul_le_mul_of_nonneg_left (sq_nonneg (Y (m^2) u - m)) mp.le
  have g := mul_lt_mul_of_pos_left (show m/2 < m^2 by nlinarith) (sub_pos.mpr hu)
  have c := congrArg (fun z => m*z) high
  rw [price]
  unfold B
  linarith

lemma lower_real (hm : 6 ≤ m) (hl : m^2 < l) (hlp : 1 < Y (m^2) l)
    (low : X (m^2) l = 1/d (m^2) l) : S (m^2) l < B m := by
  have mp : 0 < m := by linarith
  have lp : 0 < l := by nlinarith
  have dd := dp hl
  have dy : 1 < d (m^2) l := by unfold d; linarith
  have yp : 0 < Y (m^2) l := by linarith
  unfold X at low
  rw [div_eq_div_iff lp.ne' dd.ne',one_mul] at low
  have price : S (m^2) l = l^2-l*d (m^2) l*Y (m^2) l := by
    have h : Y (m^2) l ^ 2 - 1 = l / d (m^2) l := (eq_div_iff dd.ne').mpr low
    unfold S R
    rw [h]
    field_simp
  have top : Y (m^2) l ^ 2 - 1 ≤ l := by
    nlinarith [mul_pos (show 0 < Y (m^2) l ^ 2 - 1 by nlinarith) (sub_pos.mpr dy)]
  obtain ⟨a,b⟩ := shift hm hl hlp low.ge top
  let w := l*d (m^2) l*Y (m^2) l
  have wp : 0 < w := by unfold w; positivity
  have large : m^6 + m^4 + m^3 < w^2 := by
    have f : w^2 = l^2*d (m^2) l*(l+d (m^2) l) := by
      unfold w
      linear_combination l^2*d (m^2) l * low
    rw [f]
    have i := mul_lt_mul_of_pos_right (show m^4 < l^2 by nlinarith) dd
    have j := mul_lt_mul_of_pos_right i (show 0 < l+d (m^2) l by linarith)
    have q := mul_lt_mul_of_pos_left (show m^2+1 < l+d (m^2) l by linarith)
      (show 0 < m^4*d (m^2) l by positivity)
    have g := mul_lt_mul_of_pos_right a (show 0 < m^3 by positivity)
    have r := mul_pos (show 0 < m^4 by positivity) (sub_pos.mpr dy)
    unfold d at *
    linarith
  have close : (l-m^2)*m < 1/3 := by
    have f := mul_le_mul_of_nonneg_left (show 36 ≤ m^2 by nlinarith)
      (show 0 ≤ (l-m^2)*m by exact (mul_pos (sub_pos.mpr hl) mp).le)
    linarith
  have small : m*(l^2-B m) < m^4 + m^2/2 + 8/3 := by
    have q : l-m^2 < 1/3 := by nlinarith
    have g := mul_lt_mul_of_pos_left q (mul_pos (sub_pos.mpr hl) mp)
    unfold B
    linarith
  have bound : (m^4 + m^2/2 + 8/3)^2 < m^2*(m^6+m^4+m^3) := by
    have f := mul_le_mul_of_nonneg_right hm (show 0 ≤ m^4 by positivity)
    have g := mul_le_mul_of_nonneg_right (show 36 ≤ m^2 by nlinarith) (sq_nonneg m)
    nlinarith
  have less : m^4 + m^2/2 + 8/3 < m*w := by
    nlinarith [mul_lt_mul_of_pos_left large (show 0 < m^2 by positivity),mul_pos mp wp]
  have e := lt_of_mul_lt_mul_left (small.trans less) mp.le
  rw [price]
  unfold w at e
  linarith

theorem real_family (hm : 6 ≤ m) (ht : m^2 < t) (hl : m^2 < l) (hu : m^2 < u)
    (hy : 1 < Y (m^2) t) (hlp : 1 < Y (m^2) l) (hup : 1 < Y (m^2) u)
    (low : X (m^2) l = 1/d (m^2) l) (high : X (m^2) u = 1)
    (he : B m = S (m^2) t) (hT : m^2 < T)
    (eq : (Y (m^2) T - 1)*(T^2-B m) = 2*T^2) :
    1/d (m^2) t < X (m^2) t ∧ X (m^2) t < 1 ∧ 2*T/(T^2-B m) < 1/d (m^2) T := by
  have pos : 0 ≤ B m := by
    unfold B
    have mp : 0 < m := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ m^3 by positivity),
      mul_le_mul_of_nonneg_right (show 36 ≤ m^2 by nlinarith) mp.le]
  exact (reversal (by nlinarith) ht hl hu hy hlp hup low high pos he hT eq).mpr
    ⟨lower_real hm hl hlp low, upper_real hm hu hup high⟩


lemma yc {a b : ℝ} (h : k ≤ a) : ContinuousOn (Y k) (Set.Icc a b) := by
  have nz : ∀ x ∈ Set.Icc a b, d k x ≠ 0 := by
    intro x hx
    unfold d
    linarith [hx.1]
  have dc : ContinuousOn (d k) (Set.Icc a b) := by unfold d; fun_prop
  unfold Y
  fun_prop (disch := exact nz)

lemma base (hk : 6 ≤ k) : ∃ a, k < a ∧ a ≤ k+1/4 ∧ Y k a = 1 := by
  have hi := boundY hk
  have lo : Y k k = -1 := by simp [Y,d]
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc (show k ≤ k+1/4 by linarith)
    (yc le_rfl) (show 1 ∈ Set.Icc (Y k k) (Y k (k+1/4)) from ⟨by linarith,by linarith⟩)
  exact ⟨a,ha.1.lt_of_ne (by intro e; rw [← e] at eq; linarith),ha.2,eq⟩

lemma boundary (hk : 6 ≤ k) (f : ℝ → ℝ)
    (fc : ∀ a, k < a → ContinuousOn f (Set.Icc a (k+1/4)))
    (pos : ∀ a, k < a → 0 < f a) (small : f (k+1/4) ≤ 1) :
    ∃ a, k < a ∧ 1 < Y k a ∧ X k a = f a := by
  obtain ⟨a,ha,hu,he⟩ := base hk
  have cf := fc a ha
  have cy := yc (b:=k+1/4) ha.le
  have nz : ∀ x ∈ Set.Icc a (k+1/4), x ≠ 0 := by
    intro x hx
    linarith [hx.1]
  have cx : ContinuousOn (X k) (Set.Icc a (k+1/4)) := by
    unfold X
    fun_prop (disch := exact nz)
  have lo : X k a = 0 := by simp [X,he]
  have hi : 1 < X k (k+1/4) := by
    unfold X
    rw [lt_div_iff₀ (show 0 < k+1/4 by linarith)]
    nlinarith [boundY hk]
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc hu (cx.sub cf)
    (show 0 ∈ Set.Icc ((X k - f) a) ((X k - f) (k+1/4)) from
      ⟨by simp only [Pi.sub_apply]; linarith [pos a ha],
       by simp only [Pi.sub_apply]; linarith⟩)
  simp only [Pi.sub_apply,sub_eq_zero] at eq
  have az := hz.1.lt_of_ne (by intro e; rw [← e] at eq; linarith [pos a ha])
  exact ⟨z,ha.trans az,he ▸ ym (by linarith) ha az,eq⟩

lemma pre_exists (hk : 6 ≤ k) (hl : k < l) (hu : k < u)
    (hlp : 1 < Y k l) (hup : 1 < Y k u) (low : X k l = 1/d k l) (high : X k u = 1)
    (inL : S k l < s) (inU : s < S k u) :
    ∃ t, k < t ∧ 1 < Y k t ∧ s = S k t := by
  have h : l < u := by
    have q : X k l < 1 := by rw [low,div_lt_iff₀ (dp hl)]; unfold d; linarith
    rcases lt_trichotomy l u with a|rfl|a
    · exact a
    · linarith
    · linarith [xm (by linarith) hu a hup]
  have ys : ∀ x ∈ Set.Icc l u, 1 < Y k x := by
    intro x hx
    rcases hx.1.eq_or_lt with e|e
    · rw [← e]; exact hlp
    · exact hlp.trans (ym (by linarith) hl e)
  have nz : ∀ x ∈ Set.Icc l u, Y k x ^ 2 - 1 ≠ 0 := by
    intro x hx
    nlinarith [ys x hx]
  have cy := yc (b:=u) hl.le
  have cs : ContinuousOn (S k) (Set.Icc l u) := by
    unfold S R
    fun_prop (disch := exact nz)
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc h.le cs
    (show s ∈ Set.Icc (S k l) (S k u) from ⟨inL.le,inU.le⟩)
  exact ⟨z,hl.trans_le hz.1,ys z hz,e.symm⟩

lemma post_exists (hk : 6 ≤ k) (hs : s < k^2-2*k-9/16) :
    ∃ T, k < T ∧ (Y k T - 1)*(T^2-s) = 2*T^2 := by
  obtain ⟨a,ha,hu,he⟩ := base hk
  have cy := yc (b:=k+1/4) ha.le
  let f := fun z => (Y k z - 1)*(z^2-s) - 2*z^2
  have cf : ContinuousOn f (Set.Icc a (k+1/4)) := by unfold f; fun_prop
  have lo : f a ≤ 0 := by unfold f; rw [he]; nlinarith
  have hi : 0 ≤ f (k+1/4) := by
    unfold f
    have gap : 0 < (k+1/4)^2-s := by nlinarith
    have b := mul_lt_mul_of_pos_left hs (show 0 < k by linarith)
    have c := mul_lt_mul_of_pos_left (show k^2 < (k+1/4)^2 by nlinarith)
      (show 0 < k-2 by linarith)
    linarith [mul_lt_mul_of_pos_right (boundY hk) gap]
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc hu cf
    (show 0 ∈ Set.Icc (f a) (f (k+1/4)) from ⟨lo,hi⟩)
  exact ⟨z,ha.trans_le hz.1,sub_eq_zero.mp e⟩

-- The reduced equations are the result of eliminating the other classes.
def Witness (k s : ℝ) : Prop :=
  ∃ t T, k < t ∧ k < T ∧ 1 < Y k t ∧ s = S k t ∧ T^2 > s ∧
    (Y k T - 1)*(T^2-s) = 2*T^2 ∧
    1/d k t < X k t ∧ X k t < 1 ∧ 2*T/(T^2-s) < 1/d k T

theorem explicit_star (hm : 6 ≤ m) : Witness (m^2) (B m) := by
  have hk : 6 ≤ m^2 := by nlinarith
  have fc (a : ℝ) (ha : m^2 < a) :
      ContinuousOn (fun x => 1/d (m^2) x) (Set.Icc a (m^2+1/4)) := by
    have nz : ∀ x ∈ Set.Icc a (m^2+1/4), d (m^2) x ≠ 0 :=
      fun _ hx => (dp (ha.trans_le hx.1)).ne'
    have dc : ContinuousOn (d (m^2)) (Set.Icc a (m^2+1/4)) := by unfold d; fun_prop
    fun_prop (disch := exact nz)
  have small : 1/d (m^2) (m^2+1/4) ≤ 1 := by
    rw [div_le_iff₀ (dp (by linarith))]
    unfold d
    linarith
  obtain ⟨l,hl,hlp,low⟩ := boundary hk (fun x => 1/d (m^2) x) fc
    (fun _ h => div_pos zero_lt_one (dp h)) small
  obtain ⟨u,hu,hup,high⟩ := boundary hk (fun _ => 1) (fun _ _ => continuousOn_const)
    (fun _ _ => zero_lt_one) le_rfl
  have h1 := lower_real hm hl hlp low
  have h2 := upper_real hm hu hup high
  obtain ⟨t,ht,hy,he⟩ := pre_exists hk hl hu hlp hup low high h1 h2
  have bound := h2.trans (price_bound hk hu hup high)
  obtain ⟨T,hT,eq⟩ := post_exists hk bound
  exact ⟨t,T,ht,hT,hy,he,by nlinarith,eq,
    real_family hm ht hl hu hy hlp hup low high he hT eq⟩

theorem integer_stars (n : ℕ) (hn : 3 ≤ n) :
    Witness (↑((2*n)^2 : ℕ)) (↑((2*n)^4 - (2*n)^3 - n : ℕ)) := by
  have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have g : (2*n)^3 + n ≤ (2*n)^4 := by
    have a := Nat.mul_le_mul_right ((2*n)^3) (show 2 ≤ 2*n by omega)
    have b : n ≤ (2*n)^3 := by
      exact le_trans (by omega : n ≤ 2*n) (Nat.le_self_pow (by decide +kernel) _)
    rw [show (2*n)^4 = (2*n)*(2*n)^3 by ring]
    omega
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  have eq : (2*(n:ℝ))^4 - (2*n)^3 - n = B (2*n) := by unfold B; ring
  rw [eq]
  exact explicit_star (by linarith)

#print axioms reversal
#print axioms explicit_star
#print axioms integer_stars
end Stars
