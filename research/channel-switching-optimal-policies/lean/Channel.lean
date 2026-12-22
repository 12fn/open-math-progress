import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Channel
noncomputable section

theorem full_flow {a h i j : ℝ} (ha : 0 < a) (hh : h ≤ a) (hij : i ≤ j) :
    i + h * (1 - i/a) ≤ h + (1 - h/a)*j := by
  have he : i + h * (1 - i/a) = h + (1 - h/a)*i := by ring
  rw [he]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hij
    (sub_nonneg.mpr ((div_le_one ha).mpr hh))) _

theorem full_jump {x y h c : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hh : 0 ≤ h) (hc : h ≤ c) :
    h*(y-x) - c ≤ 0 := by nlinarith

theorem costly_jump {a x p c : ℝ} (ha : 0 < a) 
    (hx : 0 ≤ x) (hc : a^2 ≤ c) :
    a * (p-x + max (x-a) 0 - max (p-a) 0) ≤ c := by
  have hu : max (x-a) 0 ≤ x := max_le (by linarith) hx
  have hv : p-a ≤ max (p-a) 0 := le_max_left _ _
  exact (mul_le_mul_of_nonneg_left (show p-x + max (x-a) 0 - max (p-a) 0 ≤ a by
    linarith) ha.le).trans (by nlinarith)

def z (a p : ℝ) := 1-p/a
def low (a r k p : ℝ) :=
  a*k*((-2*(1-a)*r)*Real.log (z a p) + a*r^2*((z a p)⁻¹-1))
def gap (a r k p : ℝ) := a - a*k*r^2*(z a p)⁻¹
def upGap (a r k p : ℝ) := a - a*k*r - k*(p-a*(1-r))
def hi (a k c p : ℝ) := (2-a)*k*p-c
def d₀ (a k u : ℝ) := k*(2*(1-a)*u + a*u^2)
def d₁ (a k u : ℝ) := (1-a)*k*(2*u-u^2)
def gain (a r k : ℝ) := a+2*(1-a)*r*k

variable {a r k c p : ℝ}

theorem lower_derivs (ha : 0 < a) (hz : 0 < z a p) :
    HasDerivAt (low a r k) (d₀ a k (r / z a p)) p ∧
    HasDerivAt (fun x => low a r k x + gap a r k x) (d₁ a k (r / z a p)) p := by
  have dz : HasDerivAt (z a) (-(1/a)) p :=
    ((hasDerivAt_id' p).div_const a).const_sub 1
  have di := dz.inv hz.ne'
  have dl := (((dz.log hz.ne').const_mul (-2*(1-a)*r)).add
    ((di.sub_const 1).const_mul (a*r^2))).const_mul (a*k)
  have dg := (di.const_mul (a*k*r^2)).const_sub a
  constructor
  · convert dl using 1 <;> try rfl
    unfold d₀
    field_simp
  · convert dl.add dg using 1 <;> try rfl
    unfold d₁
    field_simp
    ring

theorem lower_flow (ha : 0 < a) (hz : 0 < z a p) :
    z a p * d₀ a k (r/z a p) + gap a r k p = gain a r k ∧
    1 + z a p * d₁ a k (r/z a p) - (1-a)/a * gap a r k p = gain a r k := by
  unfold gain d₀ d₁ gap
  constructor <;> field_simp <;> ring

theorem upper_flow (ha : 0 < a) (hk : 0 < k) (hp : a*(1-r) ≤ p) :
    z a p * ((2-a)*k) + upGap a r k p ≤ gain a r k ∧
    1 + z a p * ((1-a)*k) - (1-a)/a * upGap a r k p = gain a r k := by
  unfold z upGap gain
  constructor
  · have h := mul_nonneg hk.le (sub_nonneg.mpr hp)
    field_simp
    nlinarith
  · field_simp
    ring

theorem match_values (ha : 0 < a) (hr : 0 < r)
    (hc : c = a*k*(2-a-2*r+a*r^2+2*(1-a)*r*Real.log r)) :
    low a r k (a*(1-r)) = hi a k c (a*(1-r)) ∧
    gap a r k (a*(1-r)) = upGap a r k (a*(1-r)) := by
  have hz : z a (a*(1-r)) = r := by unfold z; field_simp; ring
  unfold low hi gap upGap
  rw [hz, hc]
  constructor <;> field_simp <;> ring

theorem slopes (ha : 0 < a) (hb : a < 1) (hk : 0 < k) {u : ℝ} (hu : u ≤ 1)
    (hu' : 0 ≤ u) :
    d₀ a k u ≤ (2-a)*k ∧ d₁ a k u ≤ (1-a)*k := by
  unfold d₀ d₁
  constructor
  · rw [mul_comm (2-a)]
    apply mul_le_mul_of_nonneg_left _ hk.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left (show u^2 ≤ 1 by nlinarith) ha.le]
  · exact mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg (1-u)])

theorem endpoint (hk : 0 < k) (ha : 0 < a) (he : k*(2-a+a*r^2) = a) :
    low a r k 0 = 0 ∧ gap a r k 0 = (2-a)*k ∧ (1-a)*k ≤ upGap a r k 1 := by
  simp only [low, z, gap, upGap, zero_div, sub_zero, Real.log_one, inv_one]
  refine ⟨by ring, by linarith, ?_⟩
  nlinarith [mul_nonneg (mul_pos ha hk).le (sq_nonneg (1-r))]

theorem rise {f d : ℝ → ℝ} {L x y : ℝ} (hxy : x ≤ y)
    (hd : ∀ t ∈ Set.Icc x y, HasDerivAt f (d t) t ∧ d t ≤ L) :
    f y - f x ≤ L*(y-x) := by
  rcases hxy.eq_or_lt with h | h
  · subst y
    simp
  have hc : ContinuousOn f (Set.Icc x y) :=
    fun t ht => (hd t ht).1.continuousAt.continuousWithinAt
  obtain ⟨w, hw, he⟩ := exists_hasDerivAt_eq_slope f d h hc
    (fun t ht => (hd t (Set.Ioo_subset_Icc_self ht)).1)
  apply (div_le_iff₀ (sub_pos.mpr h)).mp
  rw [← he]
  exact (hd w (Set.Ioo_subset_Icc_self hw)).2

theorem lower_switch (ha : 0 < a) (hb : a < 1) (hr : 0 < r)
    (hk : 0 < k) (he : k*(2-a+a*r^2) = a)
    (hc : c = a*k*(2-a-2*r+a*r^2+2*(1-a)*r*Real.log r))
    (hp : p ≤ a*(1-r)) :
    hi a k c p ≤ low a r k p ∧
    hi a k c 1 + p * upGap a r k 1 ≤ low a r k p + gap a r k p := by
  have der (x : ℝ) (hx : x ∈ Set.Icc p (a*(1-r))) :
      (HasDerivAt (low a r k) (d₀ a k (r / z a x)) x ∧ d₀ a k (r / z a x) ≤ (2-a)*k) ∧
      (HasDerivAt (fun t => low a r k t + gap a r k t) (d₁ a k (r / z a x)) x ∧
        d₁ a k (r / z a x) ≤ (1-a)*k) := by
    have h : r ≤ z a x := by
      unfold z
      have := (div_le_iff₀ ha).mpr (show x ≤ (1-r)*a by rw [mul_comm]; exact hx.2)
      linarith
    have hz := hr.trans_le h
    have hs := slopes ha hb hk ((div_le_one hz).mpr h) (div_pos hr hz).le
    have hd := lower_derivs (k := k) (r := r) ha hz
    exact ⟨⟨hd.1, hs.1⟩, ⟨hd.2, hs.2⟩⟩
  have h0 := rise (d := fun x => d₀ a k (r / z a x)) hp (fun x hx => (der x hx).1)
  have h1 := rise (d := fun x => d₁ a k (r / z a x)) hp (fun x hx => (der x hx).2)
  obtain ⟨hm, hg⟩ := match_values ha hr hc
  rw [hm] at h0
  rw [hm, hg] at h1
  have hs := (endpoint hk ha he).2.2
  have hq : a*(1-r) ≤ 1 := by nlinarith
  have ht := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (hp.trans hq))
  unfold hi upGap at *
  constructor <;> linarith

theorem upper_switch (ha : 0 < a) (hk : 0 < k) (he : k*(2-a+a*r^2) = a)
    (hp : p ≤ 1) :
    hi a k c 1 + p * upGap a r k 1 ≤ hi a k c p + upGap a r k p := by
  have ht := mul_le_mul_of_nonneg_right (endpoint hk ha he).2.2 (sub_nonneg.mpr hp)
  unfold hi upGap at *
  linarith

theorem smooth :
    d₀ a k 1 = (2-a)*k ∧ d₁ a k 1 = (1-a)*k := by
  unfold d₀ d₁
  constructor <;> ring

theorem upper_derivs :
    HasDerivAt (hi a k c) ((2-a)*k) p ∧
    HasDerivAt (fun t => hi a k c t + upGap a r k t) ((1-a)*k) p := by
  have dh := (((hasDerivAt_id' p).const_mul ((2-a)*k)).sub_const c)
  have dg := (((hasDerivAt_id' p).sub_const (a*(1-r))).const_mul k).const_sub (a-a*k*r)
  constructor
  · rw [mul_one] at dh; exact dh
  · rw [show (1-a)*k = (2-a)*k*1 + -(k*1) by ring]
    exact dh.add dg

def phi (a r : ℝ) := 2*a^2*(r-(1-a)*(r*Real.log r))/(2-a+a*r^2)

theorem threshold (ha : 0 < a) (hb : a < 1) (hc : 0 < c) (hc' : c < a^2) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ phi a r = a^2-c := by
  have hden (x : ℝ) : 0 < 2-a+a*x^2 := by
    have : 0 < 2-a := by linarith
    positivity
  have cont : Continuous (phi a) :=
    (continuous_const.mul (continuous_id'.sub
      (continuous_const.mul Real.continuous_mul_log))).div
        (continuous_const.add (continuous_const.mul (continuous_id'.pow 2)))
          (fun x => (hden x).ne')
  have hmono : StrictMonoOn (phi a) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..) cont.continuousOn ?_
    rw [interior_Icc]
    intro x hx
    obtain ⟨hx0,hx1⟩ := hx
    have dn := ((hasDerivAt_id' x).fun_sub
      ((Real.hasDerivAt_mul_log hx0.ne').const_mul (1-a))).const_mul (2*a^2)
    have dd := (((hasDerivAt_id' x).fun_pow 2).const_mul a).const_add (2-a)
    have df := (dn.fun_div dd (hden x).ne').deriv
    unfold phi
    rw [df]
    apply div_pos _ (sq_pos_of_pos (hden x))
    have hsq : 0 < 1-x^2 := by nlinarith
    have hd : 0 < 2-a-a*x^2 := by nlinarith [mul_pos ha hsq]
    have hl := Real.log_nonpos hx0.le hx1.le
    have hp : 0 < 2*a^2 * (a*(2-a)*(1-x^2) +
        (1-a)*(-Real.log x)*(2-a-a*x^2)) := by
      have : 0 < 2-a := by linarith
      exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) (neg_nonneg.mpr hl)) hd.le))
    norm_num
    linarith
  have f0 : phi a 0 = 0 := by simp [phi]
  have f1 : phi a 1 = a^2 := by simp [phi]
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) cont.continuousOn
    (show a^2-c ∈ Set.Icc (phi a 0) (phi a 1) by rw [f0,f1]; exact ⟨by linarith, by linarith⟩)
  refine ⟨x, ⟨⟨?_,?_⟩, h⟩, ?_⟩
  · exact hx.1.lt_of_ne (by intro hh; rw [← hh, f0] at h; linarith)
  · exact hx.2.lt_of_ne (by intro hh; rw [hh, f1] at h; linarith)
  · intro y hy
    exact hmono.injOn (Set.Ioo_subset_Icc_self hy.1) hx (hy.2.trans h.symm)

theorem price (ha : 0 < a) (hb : a < 1) (hf : phi a r = a^2-c)
    (he : k*(2-a+a*r^2) = a) :
    c = a*k*(2-a-2*r+a*r^2+2*(1-a)*r*Real.log r) := by
  have hd : 0 < 2-a+a*r^2 := by
    have : 0 < 2-a := by linarith
    positivity
  unfold phi at hf
  rw [div_eq_iff hd.ne'] at hf
  apply mul_right_cancel₀ hd.ne'
  calc
    _ = a^2*(2-a+a*r^2) - 2*a^2*(r-(1-a)*(r*Real.log r)) := by linarith
    _ = a*(k*(2-a+a*r^2))*(2-a-2*r+a*r^2+2*(1-a)*r*Real.log r) := by rw [he]; ring
    _ = _ := by ring

def join (q : ℝ) (f g : ℝ → ℝ) (x : ℝ) := if x < q then f x else g x

theorem join_left {q x d : ℝ} {f g : ℝ → ℝ} (hx : x < q) (hf : HasDerivAt f d x) :
    HasDerivAt (join q f g) d x :=
  hf.congr_of_eventuallyEq ((gt_mem_nhds hx).mono fun _ h => if_pos h)

theorem join_right {q x d : ℝ} {f g : ℝ → ℝ} (hx : q ≤ x) (hm : f q = g q)
    (hf : HasDerivAt f d q) (hg : HasDerivAt g d x) :
    HasDerivAt (join q f g) d x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := q)]
    apply HasDerivWithinAt.union
    · apply hf.hasDerivWithinAt.congr
      · intro t ht
        rcases (show t ≤ q from ht).eq_or_lt with he|hl
        · subst t; simp [join,hm]
        · exact if_pos hl
      · simp [join,hm]
    · exact hg.hasDerivWithinAt.congr (fun _ ht => if_neg (not_lt.mpr ht))
        (if_neg (lt_irrefl _))
  · exact hg.congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun _ ht => if_neg (not_lt.mpr ht.le))

/-- Pointwise verification system. f is the bad bias and g the good bias.
    The good intervention inequality includes the extra margin c. -/
def System (a c q v : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ p ∈ Set.Icc (0:ℝ) 1, ∃ s t : ℝ,
    HasDerivAt f s p ∧ HasDerivAt g t p ∧
    z a p * s + (g p - f p) ≤ v ∧
    1 + z a p * t - (1-a)/a * (g p - f p) = v ∧
    (1-p)*f 0 + p*g 0 - c ≤ f p ∧
    (1-p)*f 1 + p*g 1 ≤ g p ∧
    (p < q → z a p * s + (g p - f p) = v) ∧
    (q ≤ p → (1-p)*f 0 + p*g 0 - c = f p)

theorem verification (ha : 0 < a) (hb : a < 1) (hc : 0 < c) (hc' : c < a^2) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, phi a r = a^2-c ∧
      ∃ f g, System a c (a*(1-r)) (gain a r (a/(2-a+a*r^2))) f g := by
  obtain ⟨r, ⟨hr,hf⟩, _⟩ := threshold ha hb hc hc'
  let k := a/(2-a+a*r^2)
  let q := a*(1-r)
  have hd : 0 < 2-a+a*r^2 := by
    have : 0 < 2-a := by linarith
    positivity
  have hk : 0 < k := div_pos ha hd
  have he : k*(2-a+a*r^2) = a := div_mul_cancel₀ a hd.ne'
  have hv := price ha hb hf he
  obtain ⟨hm,hg⟩ := match_values ha hr.1 hv
  obtain ⟨hzero,hgood,_⟩ := endpoint hk ha he
  have hq0 : 0 < q := mul_pos ha (sub_pos.mpr hr.2)
  have hq1 : q < 1 := by unfold q; nlinarith [hr.1]
  let f := join q (low a r k) (hi a k c)
  let g := join q (fun x => low a r k x + gap a r k x)
      (fun x => hi a k c x + upGap a r k x)
  refine ⟨r, hr, hf, f, g, ?_⟩
  intro x hx
  have sb : (1-x)*f 0 + x*g 0 - c = hi a k c x := by
    simp only [f,g,join,if_pos hq0,hzero,hgood,hi]
    ring
  have sg : (1-x)*f 1 + x*g 1 = hi a k c 1 + x * upGap a r k 1 := by
    simp only [f,g,join,if_neg (not_lt.mpr hq1.le)]
    ring
  rw [sb, sg]
  rcases lt_or_ge x q with h|h
  · have hz : 0 < z a x := by
      unfold z
      exact sub_pos.mpr ((div_lt_one ha).mpr (h.trans (by unfold q; nlinarith [hr.1])))
    obtain ⟨ds,dt⟩ := lower_derivs (k:=k) (r:=r) ha hz
    obtain ⟨es,et⟩ := lower_flow (k:=k) (r:=r) ha hz
    obtain ⟨is,ig⟩ := lower_switch ha hb hr.1 hk he hv h.le
    refine ⟨_, _, join_left h ds, join_left h dt, ?_⟩
    simp only [f,g,join,if_pos h,add_sub_cancel_left]
    exact ⟨es.le,et,is,ig,fun _ => es,fun hn => (h.not_ge hn).elim⟩
  · have hz : z a q = r := by unfold z q; field_simp; ring
    obtain ⟨l0,l1⟩ := lower_derivs (k:=k) (r:=r) ha (hz.symm ▸ hr.1 : 0 < z a q)
    rw [hz, div_self hr.1.ne', (smooth (a:=a) (k:=k)).1] at l0
    rw [hz, div_self hr.1.ne', (smooth (a:=a) (k:=k)).2] at l1
    obtain ⟨d0,d1⟩ := upper_derivs (p:=x) (k:=k) (r:=r) (a:=a) (c:=c)
    obtain ⟨es,et⟩ := upper_flow ha hk h
    have ig := upper_switch (c:=c) ha hk he hx.2
    refine ⟨_, _, join_right h hm l0 d0, join_right h (congrArg₂ (· + ·) hm hg) l1 d1, ?_⟩
    simp only [f,g,join,if_neg (not_lt.mpr h),add_sub_cancel_left]
    exact ⟨es,et,le_rfl,ig,fun hl => (hl.not_ge h).elim,fun _ => trivial⟩

end
end Channel
#print axioms Channel.full_flow
#print axioms Channel.full_jump
#print axioms Channel.costly_jump
#print axioms Channel.lower_derivs
#print axioms Channel.lower_flow
#print axioms Channel.upper_flow
#print axioms Channel.match_values
#print axioms Channel.slopes
#print axioms Channel.endpoint
#print axioms Channel.rise
#print axioms Channel.lower_switch
#print axioms Channel.upper_switch
#print axioms Channel.smooth
#print axioms Channel.upper_derivs
#print axioms Channel.threshold
#print axioms Channel.price
#print axioms Channel.verification
