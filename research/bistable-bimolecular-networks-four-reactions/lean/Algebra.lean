import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

/- Algebraic steps in proof.md. All scalars in this file are real. -/
namespace Bimolecular

def P (A B C D t : ℝ) := A - B*t + C*t^2 - D*t^3
def slope (B C D t : ℝ) := -B + 2*C*t - 3*D*t^2

/-- A strict constraint on the coefficients is forced by any pair of
positive roots with derivative product nonnegative, for a nonzero polynomial. -/
theorem badRoots {A B C D u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (nz : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0)
    (pu : P A B C D u = 0) (pv : P A B C D v = 0)
    (h : 0 ≤ slope B C D u * slope B C D v) :
    ((0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D) ∨
      (A < 0 ∧ B < 0 ∧ C < 0 ∧ D < 0)) ∧ A*D < B*C := by
  unfold P at pu pv
  unfold slope at h
  have d : -B + C*(u+v) - D*(u^2+u*v+v^2) = 0 := by
    apply (mul_eq_zero.mp (show (u-v)*(-B + C*(u+v) - D*(u^2+u*v+v^2)) = 0 by
      linarith only [pu,pv])).resolve_left (sub_ne_zero.mpr hne)
  have gap := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  by_cases hd : D = 0
  · subst D
    have eb : B = C*(u+v) := by linarith only [d]
    rw [eb] at h
    have ec : C = 0 := by
      by_contra cn
      linarith only [h, mul_pos gap (sq_pos_of_ne_zero cn)]
    rw [ec] at eb
    have bz : B = 0 := by linarith only [eb]
    have az : A = 0 := by rw [bz, ec] at pu; linarith only [pu]
    simp [az, bz, ec] at nz
  let w := (C-D*(u+v))/D
  have ew : w*D = C-D*(u+v) := div_mul_cancel₀ _ hd
  have ec : C = D*(u+v+w) := by linarith only [ew]
  have eb : B = D*(u*v+u*w+v*w) := by rw [ec] at d; linarith only [d]
  have ea : A = D*(u*v*w) := by rw [eb,ec] at pu; linarith only [pu]
  rw [eb,ec] at h
  have hw : 0 < w := by
    by_contra! hn
    have l : 0 < u-w := by linarith
    have r : 0 < v-w := by linarith
    have hp := mul_pos (mul_pos gap (sq_pos_of_ne_zero hd)) (mul_pos l r)
    linarith only [h,hp]
  have m : 0 < u*v*w := by positivity
  have n : 0 < u*v+u*w+v*w := by positivity
  have o : 0 < u+v+w := by positivity
  rw [ea,eb,ec]
  constructor
  · rcases lt_or_gt_of_ne hd with hneg|hpos
    · right
      exact ⟨mul_neg_of_neg_of_pos hneg m, mul_neg_of_neg_of_pos hneg n,
        mul_neg_of_neg_of_pos hneg o, hneg⟩
    · left
      exact ⟨mul_pos hpos m, mul_pos hpos n, mul_pos hpos o, hpos⟩
  · have big : u*v*w < (u*v+u*w+v*w)*(u+v+w) :=
      calc
        _ < (u*v+u*w+v*w)*w := mul_lt_mul_of_pos_right (by
          linarith only [mul_pos hu hw, mul_pos hv hw]) hw
        _ < _ := mul_lt_mul_of_pos_left (by linarith only [hu,hv]) n
    linarith only [mul_lt_mul_of_pos_left big (sq_pos_of_ne_zero hd)]

/-- A single XZ arrow and a single YZ arrow give the two implications
xa and yd. p,g,f,q describe the two pure square arrows in the paper. -/
theorem columnBound {a b c d p g f q : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (xa : a < 0 → 0 < c → -a ≤ c) (yd : d < 0 → 0 < b → -d ≤ b)
    (hp : 0 < p) (hg : 0 ≤ g) (hgp : g ≤ p)
    (hq : 0 < q) (hf : 0 ≤ f) (hfq : f ≤ q)
    (signs : (0 < a*g+c*p ∧ 0 < -b*g-d*p ∧ 0 < -a*q-c*f ∧ 0 < b*q+d*f) ∨
      (a*g+c*p < 0 ∧ -b*g-d*p < 0 ∧ -a*q-c*f < 0 ∧ b*q+d*f < 0)) :
    (-b*g-d*p)*(-a*q-c*f) ≤ (a*g+c*p)*(b*q+d*f) := by
  rcases signs with ⟨ha,hB,hC,hD⟩|⟨ha,_,hC,_⟩
  · have an : a < 0 := by
      by_contra! nn
      linarith only [hC,mul_nonneg nn hq.le,mul_nonneg hc hf]
    have dn : d < 0 := by
      by_contra! nn
      linarith only [hB,mul_nonneg nn hp.le,mul_nonneg hb hg]
    have cp : 0 < c := by
      by_contra! nn
      linarith only [ha,mul_nonpos_of_nonpos_of_nonneg nn hp.le,
        mul_nonpos_of_nonpos_of_nonneg an.le hg]
    have bp : 0 < b := by
      by_contra! nn
      linarith only [hD,mul_nonpos_of_nonpos_of_nonneg nn hq.le,
        mul_nonpos_of_nonpos_of_nonneg dn.le hf]
    have xc := xa an cp
    have yb := yd dn bp
    have loA : -a*(p-g) ≤ a*g+c*p := by linarith only [mul_le_mul_of_nonneg_right xc hp.le]
    have loD : -d*(q-f) ≤ b*q+d*f := by linarith only [mul_le_mul_of_nonneg_right yb hq.le]
    have hiB : -b*g-d*p ≤ -d*(p-g) := by linarith only [mul_le_mul_of_nonneg_right yb hg]
    have hiC : -a*q-c*f ≤ -a*(q-f) := by linarith only [mul_le_mul_of_nonneg_right xc hf]
    calc
      _ ≤ (-d*(p-g))*(-a*(q-f)) := mul_le_mul hiB hiC hC.le (hB.le.trans hiB)
      _ = (-a*(p-g))*(-d*(q-f)) := by ring
      _ ≤ _ := mul_le_mul loA loD (mul_nonneg (neg_nonneg.mpr dn.le) (sub_nonneg.mpr hfq)) ha.le
  · have an : a < 0 := by
      by_contra! nn
      linarith only [ha,mul_nonneg nn hg,mul_nonneg hc hp.le]
    have cp : 0 < c := by
      by_contra! nn
      linarith only [hC,mul_nonpos_of_nonpos_of_nonneg nn hf, mul_neg_of_neg_of_pos an hq]
    linarith only [ha,mul_le_mul_of_nonneg_right (xa an cp) hp.le,
      mul_le_mul_of_nonpos_left hgp an.le]

theorem oppositeSigns {a b c d p g f q u v : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (xa : a < 0 → 0 < c → -a ≤ c) (yd : d < 0 → 0 < b → -d ≤ b)
    (hp : 0 < p) (hg : 0 ≤ g) (hgp : g ≤ p)
    (hq : 0 < q) (hf : 0 ≤ f) (hfq : f ≤ q)
    (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (nz : a*g+c*p ≠ 0 ∨ -b*g-d*p ≠ 0 ∨ -a*q-c*f ≠ 0 ∨ b*q+d*f ≠ 0)
    (pu : P (a*g+c*p) (-b*g-d*p) (-a*q-c*f) (b*q+d*f) u = 0)
    (pv : P (a*g+c*p) (-b*g-d*p) (-a*q-c*f) (b*q+d*f) v = 0) :
    slope (-b*g-d*p) (-a*q-c*f) (b*q+d*f) u *
      slope (-b*g-d*p) (-a*q-c*f) (b*q+d*f) v < 0 := by
  by_contra! h
  obtain ⟨hs,lt⟩ := badRoots hu hv hne nz pu pv h
  exact (not_le.mpr lt) (columnBound hb hc xa yd hp hg hgp hq hf hfq hs)

#print axioms oppositeSigns


/-- The derivative of det(U,V) at U+sV=0 equals the determinant of
the partial derivatives in the order (r,s). -/
theorem eliminant (u v w z du dv dw dz s : ℝ)
    (hx : u+s*w = 0) (hy : v+s*z = 0) :
    du*z + u*dz - dv*w - v*dw = (du+s*dw)*z - (dv+s*dz)*w := by
  linarith only [congrArg (fun t => t*dz) hx,congrArg (fun t => t*dw) hy]

/-- After the four arrows have been forced in the nonzero-axis case,
either the whole vertical line is stationary or the determinant is negative.
k is the positive factor in h(p)=(u-p)*k. -/
theorem axisTest {α β u p q k l : ℝ}
    (b : β ≠ 0) (hq : 0 < q) (hk : 0 < k) (hinv : α+β*u ≤ 0)
    (hx : (u-p)*k+q*l=0) (hy : α+β*p=0) :
    (p=u ∧ l=0) ∨ -β*q*l < 0 := by
  by_cases e : p=u
  · left
    refine ⟨e, ?_⟩
    rw [e] at hx
    exact (mul_eq_zero.mp (show q*l=0 by linarith only [hx])).resolve_left hq.ne'
  have le : 0 ≤ β*(p-u) := by linarith only [hinv,hy]
  have gt := lt_of_le_of_ne le (mul_ne_zero b (sub_ne_zero.mpr e)).symm
  right
  linarith only [mul_pos gt hk, congrArg (fun t => β*t) hx]

/-- In slope coordinates, at a singular-linear-part equilibrium. -/
theorem singularDet {b r r₀ x Q Q' H H' : ℝ}
    (hb : 0 < b) (hr : r₀ < r) (hx : 0 < x)
    (he : b*(r-r₀)+x*Q=0) (hz : H=0)
    (hd : 0 ≤ (b*(r-r₀)+2*x*Q)*(x^2*H') - (x*b+x^2*Q')*(2*x*H)) :
    H' ≤ 0 := by
  by_contra! pos
  rw [hz] at hd
  have t : b*(r-r₀)+2*x*Q < 0 := by linarith only [he,mul_pos hb (sub_pos.mpr hr)]
  linarith only [hd,mul_neg_of_neg_of_pos t (mul_pos (sq_pos_of_pos hx) pos)]

/-- Equality in the slope derivative gives a one-signed polynomial. -/
theorem stationary {A B C r : ℝ} (h : A+B*r+C*r^2=0) (d : B+2*C*r=0)
    (t : ℝ) : A+B*t+C*t^2 = C*(t-r)^2 := by
  linarith only [h,congrArg (fun z => z*(t-r)) d]

/-- The wedge argument gives t, possibly r₀ itself if r₀ is positive. -/
theorem singularSigns {A B C r t : ℝ} (ht : 0 < t) (htr : t < r)
    (h : A+B*r+C*r^2=0) (d : B+2*C*r<0) (w : A+B*t+C*t^2 ≤ 0) :
    A < 0 ∧ 0 < B ∧ C < 0 := by
  have gap := sub_pos.mpr htr
  have hr := ht.trans htr
  have left : 0 ≤ B+C*(r+t) := by
    by_contra! n
    linarith only [h,w,mul_neg_of_pos_of_neg gap n]
  have nc : C < 0 := by
    by_contra! nn
    linarith only [d,left,mul_nonneg nn gap.le]
  have hp : 0 < B+C*r := by linarith only [left,mul_neg_of_neg_of_pos nc ht]
  exact ⟨by linarith only [h,mul_pos hp hr],
    by linarith only [hp,mul_neg_of_neg_of_pos nc hr], nc⟩

/-- A single homogeneous quadratic monomial flips the determinant.
Here u,v are the logarithmic derivatives M_x/M,M_y/M. -/
theorem singleSource (a b c d x y u v : ℝ) (euler : x*u+y*v=2) :
    (a-(a*x+b*y)*u)*(d-(c*x+d*y)*v) -
    (b-(a*x+b*y)*v)*(c-(c*x+d*y)*u) = -(a*d-b*c) := by
  linarith only [congrArg (fun z => (a*d-b*c)*z) euler]

/-- Determinant in the weight coordinates (G,K) of §3.2. -/
theorem weightDet {a l r x T S : ℝ} (Tp Sp : ℝ)
    (h : x*T=a) (g : x*S=l*r-a) :
    T*(l-x*Sp) - (x*Tp)*(-S) = l*T+(l*r-a)*Tp-a*Sp := by
  linarith only [congrArg (fun z => z*Sp) h,congrArg (fun z => z*Tp) g]

#print axioms eliminant
#print axioms axisTest
#print axioms singularDet
#print axioms stationary
#print axioms singularSigns
#print axioms singleSource
#print axioms weightDet

end Bimolecular

open Filter Set Topology

namespace Bimolecular

/-- A trajectory cannot first hit the upper edge from below if its
derivative there would be strictly negative. -/
theorem barrier {r : ℝ → ℝ} {R : ℝ} (hc : Continuous r) (hi : r 0 < R)
    (edge : ∀ t, 0 < t → r t = R → ∃ d, HasDerivAt r d t ∧ d < 0)
    (t : ℝ) (ht : 0 ≤ t) : r t < R := by
  by_contra! h
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht hc.continuousOn
    (show R ∈ Icc (r 0) (r t) from ⟨hi.le,h⟩)
  have compact : IsCompact (Icc 0 t ∩ r ⁻¹' {R}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨u,hu⟩ := compact.exists_isLeast ⟨s,hs,he⟩
  have eq : r u = R := hu.1.2
  have pos : 0 < u := lt_of_le_of_ne hu.1.1.1 (by
    intro e
    rw [← e] at eq
    exact hi.ne eq)
  obtain ⟨d,der,neg⟩ := edge u pos eq
  have tend := der.tendsto_slope.mono_left (nhdsLT_le_nhdsNE u)
  have nonneg : 0 ≤ d := by
    apply ge_of_tendsto tend
    apply (show ∀ᶠ z in 𝓝[<] u, z ∈ Ioo 0 u from Ioo_mem_nhdsLT pos).mono
    intro z hz
    have before : r z < R := by
      by_contra! hn
      obtain ⟨v,hv,hve⟩ := intermediate_value_Icc hz.1.le hc.continuousOn
        (show R ∈ Icc (r 0) (r z) from ⟨hi.le,hn⟩)
      have uv : u ≤ v := hu.2 (show v ∈ Icc 0 t ∩ r ⁻¹' {R} from
        ⟨⟨hv.1,hv.2.trans (hz.2.le.trans hu.1.1.2)⟩,hve⟩)
      exact (not_le.mpr hz.2) (uv.trans hv.2)
    rw [slope_def_field,eq]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr before.le) (sub_nonpos.mpr hz.2.le)
  exact (not_le.mpr neg) nonneg

/-- A consequence of AS at zero sufficient for the proof. r=y/x, W=mx+y.
Extend r and W constantly to negative times. N(r)=Q₂(1,r)-r Q₁(1,r). -/
def SmallPaths (b m r₀ : ℝ) (H N : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R → ∃ x r W : ℝ → ℝ,
    Continuous r ∧ Continuous W ∧ r 0 < R ∧ 0 < W 0 ∧ Tendsto W atTop (𝓝 0) ∧
    ∀ t : ℝ, 0 < t →
      0 < r t ∧ 0 < x t ∧ x t < ε ∧
      HasDerivAt r (-b*(m+r t)*(r t-r₀) + x t*N (r t)) t ∧
      HasDerivAt W ((x t)^2*H (r t)) t

/-- In particular the upper edge works even when m=r₀=0.
This version actually finds a slope of strict negativity below the
interior equilibrium. -/
theorem wedge {b m r₀ rStar : ℝ} {H N : ℝ → ℝ}
    (hb : 0 < b) (hm : 0 ≤ m) (hz : 0 ≤ r₀) (hs : r₀ < rStar)
    (paths : SmallPaths b m r₀ H N) :
    ∃ t, 0 < t ∧ t < rStar ∧ H t < 0 := by
  obtain ⟨R,lo,hi⟩ := exists_between hs
  have pos := hz.trans_lt lo
  let k := b*(m+R)*(R-r₀)
  have hk : 0 < k := mul_pos (mul_pos hb (add_pos_of_nonneg_of_pos hm pos)) (sub_pos.mpr lo)
  have den : 0 < |N R|+1 := by positivity
  obtain ⟨x,r,W,cr,cw,ri,wi,lim,path⟩ := paths _ (div_pos hk den) _ pos
  have bound : ∀ t, 0 ≤ t → r t < R := by
    apply barrier cr ri
    intro t ht eq
    obtain ⟨_,xp,xs,dr,_⟩ := path t ht
    rw [eq] at dr
    refine ⟨_,dr,?_⟩
    have sm := (lt_div_iff₀ den).mp xs
    have est := mul_le_mul_of_nonneg_left (le_abs_self (N R)) xp.le
    unfold k at sm
    linarith only [sm,est,xp]
  by_contra! hn
  have inc : MonotoneOn W (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (𝕜 := ℝ) 0) cw.continuousOn
      (f' := fun t => (x t)^2*H (r t))
    · intro t ht
      rw [interior_Ici] at ht
      exact (path t ht).2.2.2.2.hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact mul_nonneg (sq_nonneg _) (hn _ (path t ht).1 ((bound t (le_of_lt ht)).trans hi))
  have bad : W 0 ≤ 0 := ge_of_tendsto lim ((eventually_ge_atTop 0).mono fun t ht =>
    inc (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr (le_refl (0 : ℝ))) (show t ∈ Ici 0 from ht) ht)
  exact (not_le.mpr wi) bad

#print axioms wedge

/-- A weighted concentration can approach its interior limit from below.
This only demands one such path. -/
def InteriorPath (H : ℝ → ℝ) : Prop :=
  ∃ (x r W : ℝ → ℝ) (L : ℝ), Continuous W ∧ W 0 < L ∧ Tendsto W atTop (𝓝 L) ∧
    ∀ t : ℝ, 0 < t → HasDerivAt W ((x t)^2*H (r t)) t

theorem somePositive {H : ℝ → ℝ} (path : InteriorPath H) : ∃ t, 0 < H t := by
  obtain ⟨x,r,W,L,cw,wi,lim,der⟩ := path
  by_contra! neg
  have dec : AntitoneOn W (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (𝕜 := ℝ) 0) cw.continuousOn
      (f' := fun t => (x t)^2*H (r t))
    · intro t ht
      rw [interior_Ici] at ht
      exact (der t ht).hasDerivWithinAt
    · intro t _
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg _)
  have bad : L ≤ W 0 := le_of_tendsto lim ((eventually_ge_atTop 0).mono fun t ht =>
    dec (mem_Ici.mpr (le_refl (0 : ℝ))) (show t ∈ Ici 0 from ht) ht)
  exact (not_le.mpr wi) bad

/-- With the reduced equilibrium equations, determinant sign and the two
path properties from asymptotic stability, the quadratic coefficients
must be strictly alternating. No nonsingularity assumed at either point. -/
theorem singularRestriction {b m r₀ r x Q Q' A B C : ℝ} {N : ℝ → ℝ}
    (hb : 0 < b) (hm : 0 ≤ m) (hz : 0 ≤ r₀) (hr : r₀ < r) (hx : 0 < x)
    (origin : SmallPaths b m r₀ (fun t => A+B*t+C*t^2) N)
    (inside : InteriorPath (fun t => A+B*t+C*t^2))
    (e₁ : b*(r-r₀)+x*Q=0) (e₂ : A+B*r+C*r^2=0)
    (hd : 0 ≤ (b*(r-r₀)+2*x*Q)*(x^2*(B+2*C*r)) -
               (x*b+x^2*Q')*(2*x*(A+B*r+C*r^2))) :
    A < 0 ∧ 0 < B ∧ C < 0 := by
  have weak := singularDet hb hr hx e₁ e₂ hd
  obtain ⟨t,ht,tr,nt⟩ := wedge hb hm hz hr origin
  obtain ⟨v,pv⟩ := somePositive inside
  change A+B*t+C*t^2 < 0 at nt
  change 0 < A+B*v+C*v^2 at pv
  rcases weak.lt_or_eq with lt|eq
  · exact singularSigns ht tr e₂ lt nt.le
  · rw [stationary e₂ eq] at nt pv
    have cneg := neg_of_mul_neg_left nt (sq_nonneg _)
    exact False.elim ((not_le.mpr pv) (mul_nonpos_of_nonpos_of_nonneg cneg.le (sq_nonneg _)))

#print axioms singularRestriction

/-- At the equilibrium, u and v are the two contributions to T, and s,t
those to S, ordered by increasing y-degree i<j. The last hypothesis
on s is the elementary arrow fact that a weight gain preserves total. -/
theorem invertibleRestriction {i j r x l a u v s t Tp Sp : ℝ}
    (order : i < j) (hr : 0 < r) (hx : 0 < x) (hl : 0 < l) (ha : 0 < a)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (gain : 0 < u → s = 0)
    (eqn : x*(u+v) = a)
    (dT : r*Tp=i*u+j*v) (dS : r*Sp=i*s+j*t)
    (hd : (u+v)*(l-x*Sp) - (x*Tp)*(-(s+t)) ≤ 0) :
    0 < u ∧ s=0 ∧ 0 < t := by
  have sum : 0 < u+v := by
    by_contra! nn
    linarith only [eqn,ha,mul_nonpos_of_nonneg_of_nonpos hx.le nn]
  have neg : Tp*(s+t) - (u+v)*Sp < 0 := by
    by_contra! nn
    linarith only [hd,mul_pos sum hl,mul_nonneg hx.le nn]
  have iden : r*(Tp*(s+t)-(u+v)*Sp) = (j-i)*(v*s-u*t) := by
    linarith only [congrArg (fun z => z*(s+t)) dT,congrArg (fun z => z*(u+v)) dS]
  have cross : v*s-u*t < 0 := by
    apply neg_of_mul_neg_right _ (sub_nonneg.mpr order.le)
    rw [← iden]
    exact mul_neg_of_pos_of_neg hr neg
  have up : 0 < u := by
    by_contra! nn
    have vp : 0 < v := by linarith only [nn,sum]
    linarith only [cross,mul_nonneg vp.le hs,mul_nonpos_of_nonpos_of_nonneg nn ht]
  have zero := gain up
  refine ⟨up,zero,?_⟩
  rw [zero] at cross
  by_contra! nn
  linarith only [cross,mul_nonpos_of_nonneg_of_nonpos up.le nn]

#print axioms invertibleRestriction
end Bimolecular
