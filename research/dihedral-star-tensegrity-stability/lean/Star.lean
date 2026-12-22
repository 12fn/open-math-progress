import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Real Finset

/- Indices follow the alternating cable/strut circuit, so the cable step is one. -/
namespace Star
noncomputable section
variable {n : ℕ} [NeZero n]
abbrev I (n : ℕ) := ZMod n
structure Field (n : ℕ) where
  a : I n → ℝ
  b : I n → ℝ
  u : ℝ
  l : ℝ

lemma cycle (f : I n → ℝ) : ∑ i, f (i+1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : I n)) f

lemma connected (f : I n → ℝ) (hf : ∀ i, f (i+1) = f i) (i : I n) : f i = f 0 := by
  have p (k : ℕ) : f (k : I n) = f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hf, ih]
  simpa using p i.val

-- A horizontal coordinate is in equilibrium if these boundary balances hold.
-- The centre balances will follow by summing them.
def Balanced (s : ℝ) (x : Field n) : Prop :=
  x.u = 0 ∧ x.l = 0 ∧
  (∀ i, x.b (i+1) - x.b i = 2*s*x.a i) ∧
  (∀ i, x.a i - x.a (i+1) = 2*s*x.b (i+1))

structure Geometry (s c : ℝ) (x y : Field n) : Prop where
  bx : Balanced s x
  by' : Balanced s y
  unitA : ∀ i, x.a i ^ 2 + y.a i ^ 2 = 1
  unitB : ∀ i, x.b i ^ 2 + y.b i ^ 2 = 1
  dotS : ∀ i, x.a i * x.b i + y.a i * y.b i = -s
  dotC : ∀ i, x.a i * x.b (i+1) + y.a i * y.b (i+1) = s
  detS : ∀ i, y.a i * x.b i - x.a i * y.b i = c
  detC : ∀ i, y.a i * x.b (i+1) - x.a i * y.b (i+1) = c

def angle (p : ℝ) (i : I n) := (i.val : ℝ) * (2*p)
def coord (n : ℕ) [NeZero n] (p : ℝ) (f : ℝ → ℝ) : Field n :=
  ⟨fun i => f (angle p i), fun i => f (angle p i - π/2 - p), 0, 0⟩

lemma turn {p : ℝ} {v : ℕ} (hp : n * p = v * π) (i : I n) :
    ∃ k : ℕ, angle p i + 2*p = angle p (i+1) + k * (2*π) := by
  let q := (i.val+1) / n
  refine ⟨q*v, ?_⟩
  have hv : (i+1).val + n*q = i.val+1 := by
    have e : (i+1).val = (i.val+1)%n := by
      rw [← ZMod.val_natCast]
      simp
    rw [e]
    exact Nat.mod_add_div _ _
  have e : ((i+1).val : ℝ) + n*(q : ℝ) = i.val+1 := by exact_mod_cast hv
  unfold angle
  push_cast
  linear_combination -2*p*e + 2*q*hp

lemma geom {p : ℝ} {v : ℕ} (hp : n * p = v * π) :
    Geometry (sin p) (cos p) (coord n p cos) (coord n p sin) := by
  have trig (i : I n) (d : ℝ) :
      cos (angle p (i+1) - d) = cos (angle p i + 2*p - d) ∧
      sin (angle p (i+1) - d) = sin (angle p i + 2*p - d) := by
    obtain ⟨k, hk⟩ := turn hp i
    rw [hk, show angle p (i+1) + k * (2*π) - d =
      angle p (i+1) - d + k * (2*π) by ring, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
    exact ⟨rfl,rfl⟩
  have aux (i : I n) :
      cos (angle p (i+1)) = cos (angle p i + (p+p)) ∧
      sin (angle p (i+1)) = sin (angle p i + (p+p)) ∧
      cos (angle p (i+1) - π/2 - p) = sin (angle p i + p) ∧
      sin (angle p (i+1) - π/2 - p) = -cos (angle p i + p) := by
    obtain ⟨a,b⟩ := trig i 0
    obtain ⟨d,e⟩ := trig i (π/2+p)
    simp only [show angle p i + 2*p - (π/2+p) = angle p i + p - π/2 by ring,
        cos_sub_pi_div_two, sin_sub_pi_div_two, ← sub_sub] at d e
    simp only [sub_zero, two_mul] at a b
    exact ⟨a,b,d,e⟩
  constructor
  · refine ⟨rfl,rfl,?_,?_⟩
    all_goals
      intro i
      obtain ⟨a,b,d,e⟩ := aux i
      simp only [coord,a,d]
      simp only [cos_sub,sin_sub,cos_add,sin_add,cos_pi_div_two,sin_pi_div_two]
      first | ring1 | linear_combination -cos (angle p i) * sin_sq_add_cos_sq p
  · refine ⟨rfl,rfl,?_,?_⟩
    all_goals
      intro i
      obtain ⟨a,b,d,e⟩ := aux i
      simp only [coord,b,e]
      simp only [cos_sub,sin_sub,cos_add,sin_add,cos_pi_div_two,sin_pi_div_two]
      first | ring1 | linear_combination -sin (angle p i) * sin_sq_add_cos_sq p
  · intro i; exact cos_sq_add_sin_sq _
  · intro i; exact cos_sq_add_sin_sq _
  all_goals
    intro i
    obtain ⟨a,b,d,e⟩ := aux i
    simp only [coord,d,e]
    simp only [cos_sub,sin_sub,cos_add,sin_add,cos_pi_div_two,sin_pi_div_two]
    first
    | linear_combination -sin p * sin_sq_add_cos_sq (angle p i)
    | linear_combination sin p * sin_sq_add_cos_sq (angle p i)
    | linear_combination cos p * sin_sq_add_cos_sq (angle p i)

variable {s c h : ℝ} {x y : Field n}

def top (i : I n) (w : Field n) := w.a i - w.u
def bot (i : I n) (w : Field n) := w.b i - w.l
def rod (i : I n) (w : Field n) := w.a i - w.b i
def cab (i : I n) (w : Field n) := w.a i - w.b (i+1)

def term (s : ℝ) (w t : Field n) (i : I n) :=
  2*s*(top i w * top i t + bot i w * bot i t) - rod i w * rod i t + cab i w * cab i t

def B (s : ℝ) (w t : Field n) := ∑ i, term s w t i

lemma telescope (f : I n → ℝ) : (∑ i, (f (i+1) - f i)) = 0 := by
  rw [sum_sub_distrib, cycle, sub_self]

lemma null_xy (hx : Balanced s x) (w : Field n) : B s x w = 0 := by
  obtain ⟨hu,hl,ha,hb⟩ := hx
  let f := fun i => (x.b i - x.a i - 2*s*x.b i)*(w.b i - w.l)
                    + x.b i * (w.l - w.u)
  refine Eq.trans (b := ∑ i, (f (i+1) - f i)) (sum_congr rfl ?_) (telescope f)
  intro i _
  simp only [f,term,top,bot,rod,cab,hu,hl]
  linear_combination -(w.a i - w.u) * ha i - (w.b (i+1) - w.l) * hb i

def height (n : ℕ) (h : ℝ) : Field n := ⟨fun _ => h, fun _ => 0, h, 0⟩
lemma null_z (w : Field n) : B s (height n h) w = 0 := by
  refine Eq.trans (b := ∑ i, (-h*w.b (i+1) - -h*w.b i)) (sum_congr rfl ?_)
    (telescope (fun i => -h*w.b i))
  intro i _
  simp only [term,top,bot,rod,cab,height]
  ring

structure Vel (n : ℕ) where
  X : Field n
  Y : Field n
  Z : Field n

def Q (s : ℝ) (w : Vel n) := B s w.X w.X + B s w.Y w.Y + B s w.Z w.Z

def rate (x y : Field n) (h : ℝ) (w : Vel n) (D : Field n → ℝ) :=
  D x * D w.X + D y * D w.Y + D (height n h) * D w.Z

def Feasible (x y : Field n) (h : ℝ) (w : Vel n) :=
  ∀ i, rate x y h w (top i) ≤ 0 ∧ rate x y h w (bot i) ≤ 0 ∧
    0 ≤ rate x y h w (rod i) ∧ rate x y h w (cab i) ≤ 0

def Bars (x y : Field n) (h : ℝ) (w : Vel n) :=
  ∀ i, rate x y h w (top i) = 0 ∧ rate x y h w (bot i) = 0 ∧
    rate x y h w (rod i) = 0 ∧ rate x y h w (cab i) = 0

variable {w : Vel n}

lemma balance (g : Geometry s c x y) (h : ℝ) (w : Vel n) :
    ∑ i, (rate x y h w (rod i) - rate x y h w (cab i) -
      2*s*(rate x y h w (top i) + rate x y h w (bot i))) = 0 := by
  have e : -(B s x w.X + B s y w.Y + B s (height n h) w.Z) = 0 := by
    rw [null_xy g.bx, null_xy g.by', null_z]; ring
  unfold B at e
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_neg_distrib] at e
  refine Eq.trans (sum_congr rfl ?_) e
  intro i _
  unfold term rate
  ring

lemma taut (g : Geometry s c x y) (hs : 0 < s) (hw : Feasible x y h w) : Bars x y h w := by
  have e := balance g h w
  rw [Fintype.sum_eq_zero_iff_of_nonneg] at e
  · intro i
    have z := congrFun e i
    simp only [Pi.zero_apply] at z
    obtain ⟨a,b,r,d⟩ := hw i
    have a' := mul_nonpos_of_nonneg_of_nonpos hs.le a
    have b' := mul_nonpos_of_nonneg_of_nonpos hs.le b
    refine ⟨(mul_eq_zero.mp (show s * rate x y h w (top i) = 0 by linarith)).resolve_left hs.ne',
      (mul_eq_zero.mp (show s * rate x y h w (bot i) = 0 by linarith)).resolve_left hs.ne',
      by linarith, by linarith⟩
  · intro i
    obtain ⟨a,b,r,d⟩ := hw i
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (add_nonpos a b)).trans (sub_nonneg.mpr (d.trans r)))

def mix (w x y : Field n) (a b d : ℝ) : Field n :=
  ⟨fun i => w.a i + a*x.a i + b*y.a i + d, fun i => w.b i + a*x.b i + b*y.b i + d,
    w.u + a*x.u + b*y.u + d, w.l + a*x.l + b*y.l + d⟩

lemma mix_left (w x y t : Field n) (a b d s : ℝ) :
    B s (mix w x y a b d) t = B s w t + a*B s x t + b*B s y t := by
  unfold B
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  simp only [term,top,bot,rod,cab,mix]
  ring

lemma symmB (w t : Field n) : B s w t = B s t w := by
  refine sum_congr rfl ?_
  intro i _
  unfold term
  ring

lemma mix_sq (w : Field n) (a b d : ℝ)
    (hx : ∀ t, B s x t = 0) (hy : ∀ t, B s y t = 0) :
    B s (mix w x y a b d) (mix w x y a b d) = B s w w := by
  rw [mix_left,hx,hy,symmB w,mix_left,hx,hy]; ring

-- Remove two tilts and two horizontal translations.
def gauge (x y : Field n) (h : ℝ) (w : Vel n) (a b d e : ℝ) : Vel n :=
  ⟨mix w.X (height n h) (height n h) (-a) 0 (-d),
   mix w.Y (height n h) (height n h) (-b) 0 (-e), mix w.Z x y a b 0⟩

lemma energy_gauge (g : Geometry s c x y) (a b d e : ℝ) :
    Q s (gauge x y h w a b d e) = Q s w := by
  unfold Q gauge
  dsimp
  rw [mix_sq _ _ _ _ null_z null_z, mix_sq _ _ _ _ null_z null_z,
    mix_sq _ _ _ _ (null_xy g.bx) (null_xy g.by')]

omit [NeZero n] in
lemma bars_gauge (hw : Bars x y h w) (a b d e : ℝ) :
    Bars x y h (gauge x y h w a b d e) := by
  intro i
  obtain ⟨t,u,r,f⟩ := hw i
  simp only [rate,top,bot,rod,cab,gauge,mix] at *
  exact ⟨by linear_combination t, by linear_combination u,
    by linear_combination r, by linear_combination f⟩

def FixedXY (w : Vel n) : Prop :=
  w.X.u = 0 ∧ w.X.l = 0 ∧ w.Y.u = 0 ∧ w.Y.l = 0

omit [NeZero n] in
lemma fix_centres (hh : 0 < h) (x y : Field n) (w : Vel n) :
    ∃ a b d e, FixedXY (gauge x y h w a b d e) := by
  refine ⟨(w.X.u - w.X.l)/h, (w.Y.u - w.Y.l)/h, w.X.l, w.Y.l, ?_⟩
  simp only [FixedXY,gauge,mix,height]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

def Node (f : Field n → ℝ) :=
  f = Field.u ∨ f = Field.l ∨ (∃ i, f = fun r => r.a i) ∨ (∃ i, f = fun r => r.b i)

def spin (x y : Field n) (w : Vel n) (t z : ℝ) : Prop :=
  ∀ f : Field n → ℝ, Node f → f w.X = -t*f y ∧ f w.Y = t*f x ∧ f w.Z = z

-- At every point P, velocity is (d,e,z) + (-b,a,t) × P.
def Rigid (x y : Field n) (h : ℝ) (w : Vel n) : Prop :=
  ∃ a b d e t z : ℝ, ∀ f : Field n → ℝ, Node f →
    f w.X = d + a*f (height n h) - t*f y ∧
    f w.Y = e + b*f (height n h) + t*f x ∧
    f w.Z = z - a*f x - b*f y

omit [NeZero n] in
lemma rigid_of_spin {a b d e t z : ℝ} (hz : spin x y (gauge x y h w a b d e) t z) :
    Rigid x y h w := by
  refine ⟨a,b,d,e,t,z,?_⟩
  intro f hf
  obtain ⟨one,two,three⟩ := hz f hf
  rcases hf with (rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩) <;>
    simp only [gauge,mix] at one two three ⊢ <;>
    exact ⟨by linear_combination one, by linear_combination two, by linear_combination three⟩

lemma tangent {x y u v : ℝ} (hn : x^2 + y^2 = 1) (hr : x*u + y*v = 0) :
    u = -(x*v-y*u)*y ∧ v = (x*v-y*u)*x := by
  constructor
  · linear_combination x*hr - u*hn
  · linear_combination y*hr - v*hn

def Tangents (x y : Field n) (w : Vel n) (a b : I n → ℝ) : Prop :=
  (∀ i, w.X.a i = -(a i)*y.a i ∧ w.Y.a i = a i*x.a i) ∧
  (∀ i, w.X.b i = -(b i)*y.b i ∧ w.Y.b i = b i*x.b i)

omit [NeZero n] in
lemma resolve (g : Geometry s c x y) (hw : Bars x y h w) (hf : FixedXY w) :
    ∃ a b, Tangents x y w a b := by
  obtain ⟨xu,xl,yu,yl⟩ := hf
  refine ⟨fun i => x.a i*w.Y.a i-y.a i*w.X.a i, fun i => x.b i*w.Y.b i-y.b i*w.X.b i,
    fun i => tangent (g.unitA i) ?_, fun i => tangent (g.unitB i) ?_⟩
  · simpa [rate,top,height,xu,yu,g.bx.1,g.by'.1] using (hw i).1
  · simpa [rate,bot,height,xl,yl,g.bx.2.1,g.by'.2.1] using (hw i).2.1

variable {a b : I n → ℝ}

omit [NeZero n] in
lemma rod_eq (g : Geometry s c x y) (hw : Bars x y h w)
    (ht : Tangents x y w a b) (i : I n) :
    h * rod i w.Z = -c * (a i - b i) := by
  have hr := (hw i).2.2.1
  simp only [rate, rod, height, (ht.1 i).1, (ht.1 i).2, (ht.2 i).1, (ht.2 i).2] at hr
  unfold rod
  linear_combination hr - (a i - b i)*g.detS i

omit [NeZero n] in
lemma horizontal (g : Geometry s c x y) (hf : FixedXY w) (ht : Tangents x y w a b)
    (i : I n) :
    term s w.X w.X i + term s w.Y w.Y i =
    s*((a i-b i)^2 + (a i-b (i+1))^2) +
    ((1-s)*(b (i+1))^2 - (1-s)*(b i)^2) := by
  obtain ⟨xu,xl,yu,yl⟩ := hf
  simp only [term,top,bot,rod,cab,xu,xl,yu,yl,(ht.1 i).1,(ht.1 i).2,
    (ht.2 i).1,(ht.2 i).2,(ht.2 (i+1)).1,(ht.2 (i+1)).2]
  linear_combination (2*s*(a i)^2)*g.unitA i + ((2*s-1)*(b i)^2)*g.unitB i +
    (b (i+1))^2*g.unitB (i+1) + (2*a i*b i)*g.dotS i - (2*a i*b (i+1))*g.dotC i

def part (s c h : ℝ) (z : Field n) (a b : I n → ℝ) (i : I n) :=
  (s*h^2-c^2)*(a i-b i)^2 + s*h^2*(a i-b (i+1))^2 +
  2*s*h^2*((top i z)^2 + (bot i z)^2) + h^2*(cab i z)^2

theorem identity (g : Geometry s c x y) (hw : Bars x y h w) (hf : FixedXY w)
    (ht : Tangents x y w a b) :
    h^2 * Q s w = ∑ i, part s c h w.Z a b i := by
  let f := fun i => (1-s)*(b i)^2
  have eq : Q s w = ∑ i, (s*((a i-b i)^2 + (a i-b (i+1))^2) + term s w.Z w.Z i) := by
    unfold Q B
    rw [← sum_add_distrib, ← sum_add_distrib]
    conv_rhs => rw [← add_zero (∑ _, _), ← telescope f, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    rw [horizontal g hf ht]
    unfold f
    ring
  rw [eq, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  have e := congrArg (fun x : ℝ => x^2) (rod_eq g hw ht i)
  unfold part term
  linear_combination -e

omit [NeZero n] in
lemma part_nn (hs : 0 < s) (hh : 0 < h) (hc : c^2 < s*h^2)
    (z : Field n) (a b : I n → ℝ) (i : I n) : 0 ≤ part s c h z a b i := by
  have := sub_pos.mpr hc
  unfold part
  positivity

omit [NeZero n] in
lemma part_zero (hs : 0 < s) (hh : 0 < h) (hc : c^2 < s*h^2)
    {z : Field n} {i : I n} (e : part s c h z a b i = 0) :
    a i = b i ∧ a i = b (i+1) ∧ z.a i = z.u ∧ z.b i = z.l ∧ z.a i = z.b (i+1) := by
  have k := sub_pos.mpr hc
  have aux {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 0) :
      u = 0 ∧ v = 0 := by constructor <;> linarith
  unfold part at e
  obtain ⟨e₁,e₂⟩ := aux (by positivity) (by positivity) e
  obtain ⟨e₃,e₄⟩ := aux (by positivity) (by positivity) e₁
  obtain ⟨e₅,e₆⟩ := aux (by positivity) (by positivity) e₃
  have e₇ := (mul_eq_zero.mp e₄).resolve_left (by positivity)
  obtain ⟨e₈,e₉⟩ := aux (by positivity) (by positivity) e₇
  have aux' {x y : ℝ} (e : (x-y)^2 = 0) : x=y := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  exact ⟨aux' ((mul_eq_zero.mp e₅).resolve_left k.ne'),
    aux' ((mul_eq_zero.mp e₆).resolve_left (by positivity)), aux' e₈, aux' e₉,
    aux' ((mul_eq_zero.mp e₂).resolve_left (by positivity))⟩

lemma zero_spin (g : Geometry s c x y) (hw : Bars x y h w) (hf : FixedXY w)
    (hs : 0 < s) (hh : 0 < h) (hc : c^2 < s*h^2) (hq : Q s w ≤ 0) :
    ∃ t z, spin x y w t z := by
  obtain ⟨a,b,ht⟩ := resolve g hw hf
  have nn : 0 ≤ part s c h w.Z a b := part_nn hs hh hc _ _ _
  have he : (∑ i, part s c h w.Z a b i) = 0 := by
    refine le_antisymm ?_ (sum_nonneg (fun i _ => nn i))
    rw [← identity g hw hf ht]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) hq
  have z := (Fintype.sum_eq_zero_iff_of_nonneg nn).mp he
  have p (i : I n) := part_zero hs hh hc (show part s c h w.Z a b i = 0 from congrFun z i)
  have eb := connected b (fun i => (p i).2.1.symm.trans (p i).1)
  have ea (i) := (p i).1.trans (eb i)
  have ez : w.Z.l = w.Z.u :=
    (p (0+1)).2.2.2.1.symm.trans ((p 0).2.2.2.2.symm.trans (p 0).2.2.1)
  obtain ⟨xu,xl,yu,yl⟩ := hf
  refine ⟨b 0,w.Z.u,?_⟩
  intro f hf
  rcases hf with (rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩)
  · simp [xu,yu,g.bx.1,g.by'.1]
  · simp [xl,yl,g.bx.2.1,g.by'.2.1,ez]
  · simp only [(ht.1 i).1,(ht.1 i).2,ea,(p i).2.2.1,and_self]
  · simp only [(ht.2 i).1,(ht.2 i).2,eb,(p i).2.2.2.1,ez,and_self]

theorem stable (g : Geometry s c x y) (hs : 0 < s) (hh : 0 < h) (hc : c^2 < s*h^2)
    (hw : Feasible x y h w) (hn : ¬ Rigid x y h w) : 0 < Q s w := by
  by_contra! e
  obtain ⟨a,b,d,f,hf⟩ := fix_centres hh x y w
  obtain ⟨t,z,hz⟩ := zero_spin g (bars_gauge (taut g hs hw) a b d f) hf hs hh hc
    (by rwa [energy_gauge g])
  exact hn (rigid_of_spin hz)

def phi (n v : ℕ) := (v : ℝ)*π/n

-- The circuit visits every physical label exactly once on each layer.
omit [NeZero n] in
theorem numbering {v : ℕ} (co : Nat.Coprime n v) :
    ∃ e : Equiv.Perm (I n), (∀ i, e i = (v : I n)*i) ∧
      (∀ i, e (i+1) = e i + (v : I n)) := by
  refine ⟨(ZMod.unitOfCoprime v co.symm).mulLeft, fun i => rfl, fun i => ?_⟩
  change (v : I n)*(i+1) = (v : I n)*i + (v : I n)
  rw [mul_add,mul_one]

theorem tall {v : ℕ} (hn : 3 ≤ n) (hv : 1 ≤ v) (hl : 2*v ≤ n) (co : Nat.Coprime n v)
    (ht : cos (phi n v) / √(sin (phi n v)) < h) :
    (∃ e : Equiv.Perm (I n), (∀ i, e i = (v : I n)*i) ∧
      (∀ i, e (i+1) = e i + (v : I n))) ∧
    0 < sin (phi n v) ∧
    Geometry (sin (phi n v)) (cos (phi n v)) (coord n (phi n v) cos) (coord n (phi n v) sin) ∧
    (∀ w : Vel n, Feasible (coord n (phi n v) cos) (coord n (phi n v) sin) h w →
      ¬Rigid (coord n (phi n v) cos) (coord n (phi n v) sin) h w → 0 < Q (sin (phi n v)) w) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hl' : 2*(v : ℝ) ≤ n := by exact_mod_cast hl
  have eq : n * phi n v = v * π := by unfold phi; field_simp
  have hp : 0 < phi n v := by unfold phi; positivity
  have hp' : phi n v ≤ π / 2 := by
    apply le_of_mul_le_mul_left _ hn'
    rw [eq]
    linarith [mul_le_mul_of_nonneg_right hl' pi_pos.le]
  have hs := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
  have hc := cos_nonneg_of_mem_Icc (x := phi n v) ⟨by linarith [pi_pos], hp'⟩
  have hh := lt_of_le_of_lt (div_nonneg hc (sqrt_nonneg _)) ht
  have bound : cos (phi n v)^2 < sin (phi n v)*h^2 := by
    have H := (div_lt_iff₀ (sqrt_pos_of_pos hs)).mp ht
    have H' := pow_lt_pow_left₀ H hc (by decide : (2:ℕ) ≠ 0)
    rwa [mul_pow,sq_sqrt hs.le,mul_comm] at H'
  exact ⟨numbering co,hs,geom eq,fun _ => stable (geom eq) hs hh bound⟩

#print axioms Star.balance
#print axioms Star.tall
end
end Star
