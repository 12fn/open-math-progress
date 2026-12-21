import Mathlib

/-! Analytic and discrete estimates for weighted square-octagon strips. -/
open Real Filter Topology
noncomputable section
namespace Octagon

structure Range (L b : ℝ) : Prop where
  nonneg : 0 ≤ L
  pos : 0 < b
  cap : b ≤ 27/50
  activity : L * (2-b)^3 ≤ 27*b

variable {L b : ℝ}

def msg (z x y t : ℝ) := arsinh (z / (cosh x * cosh y * cosh t))
def charge (v : ℝ) := 2 * log (cosh v)

theorem charge_eq (v : ℝ) : charge v = log (1 + sinh v ^ 2) := by
  rw [show 1 + sinh v ^ 2 = cosh v ^ 2 by linarith [cosh_sq_sub_sinh_sq v],
      log_pow, Nat.cast_ofNat]
  rfl

theorem terminal {r s : ℝ} (hr : 0 ≤ r) (_hs : 0 ≤ s)
    (h : r ≤ L) (g : s ≤ L) : (arsinh √r - arsinh √s)^2 ≤ L := by
  have one {u : ℝ} (hu : u ≤ L) : arsinh √u ≤ √L := by
    have ha := self_le_sinh_iff.mpr (arsinh_nonneg_iff.mpr (sqrt_nonneg u))
    rw [sinh_arsinh] at ha
    exact ha.trans (sqrt_le_sqrt hu)
  have hn := arsinh_nonneg_iff.mpr (sqrt_nonneg r)
  have hp := arsinh_nonneg_iff.mpr (sqrt_nonneg s)
  rw [← sq_abs, ← sq_sqrt (hr.trans h), sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _), abs_le]
  constructor <;> linarith [one h, one g]

private theorem pairCore (h : Range L b) {s r p x y : ℝ}
    (hs : 0 ≤ s) (hr : r ≤ L*s^2) (hp : 0 ≤ p)
    (hrp : p*(1+r) = r) (hp1 : p ≤ 1)
    (hxy : x + y ≤ 2*(1-s)) : p*(x+y) ≤ b := by
  have hu : 0 ≤ (2-b)/3 := by linarith [h.cap]
  have hmax : L*s^2*(2-b-2*s) ≤ b := by
    linarith only [h.activity, mul_nonneg h.nonneg (mul_nonneg
      (sq_nonneg (s-(2-b)/3)) (show 0 ≤ 2*s+(2-b)/3 by positivity))]
  have q : p * (1 + L*s^2) ≤ L*s^2 := by
    nlinarith only [hrp, mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hr)]
  apply (mul_le_mul_iff_left₀ (show 0 < 1 + L*s^2 by have := h.nonneg; positivity)).mp
  have haux := mul_le_mul_of_nonneg_left hxy (show 0 ≤ p*(1+L*s^2) by
    have := h.nonneg; positivity)
  by_cases ht : 0 ≤ 1-s
  · linarith only [haux, hmax, mul_le_mul_of_nonneg_right q ht]
  · have h1 : p*(x+y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
    have : 0 ≤ 1+L*s^2 := by have := h.nonneg; positivity
    exact mul_le_mul_of_nonneg_right (h1.trans h.pos.le) this

private theorem complement (x : ℝ) : tanh x ^ 2 + (cosh x)⁻¹ ^ 2 = 1 := by
  rw [tanh_eq_sinh_div_cosh, div_pow, inv_pow]
  have hx := cosh_pos x
  field_simp
  linarith [cosh_sq_sub_sinh_sq x]

theorem pairBound (h : Range L b) {z : ℝ} (hz : z^2 ≤ L) (x y t : ℝ) :
    tanh (msg z x y t) ^ 2 * (tanh x ^ 2 + tanh y ^ 2) ≤ b := by
  let v := msg z x y t
  have hx := cosh_pos x
  have hy := cosh_pos y
  have ht := cosh_pos t
  apply pairCore h (s := (cosh x)⁻¹ * (cosh y)⁻¹) (r := sinh v ^ 2)
  · positivity
  · unfold v msg
    rw [sinh_arsinh, div_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow]
    field_simp
    nlinarith [one_le_cosh t, h.nonneg, mul_nonneg h.nonneg
      (show 0 ≤ cosh t ^ 2 - 1 by nlinarith [one_le_cosh t])]
  · exact sq_nonneg _
  · change tanh v ^ 2 * (1+sinh v ^ 2) = sinh v ^ 2
    rw [show 1+sinh v ^ 2 = cosh v ^ 2 by linarith [cosh_sq_sub_sinh_sq v],
      tanh_eq_sinh_div_cosh, div_pow, div_mul_cancel₀ _ (by positivity)]
  · exact (tanh_sq_lt_one _).le
  · linarith only [complement x, complement y,
      sq_nonneg ((cosh x)⁻¹ - (cosh y)⁻¹)]


def path (x d u : ℝ) := x + u*d

private theorem pathDeriv (x d u : ℝ) :
    HasDerivAt (path x d) d u := by
  exact (((hasDerivAt_id' u).mul_const d).const_add x).congr_deriv (one_mul _)

def slope (z x y t d e f : ℝ) :=
  -tanh (msg z x y t) * (tanh x*d + tanh y*e + tanh t*f)

private theorem along (z x y t d e f u : ℝ) :
    HasDerivAt (fun v => msg z (path x d v) (path y e v) (path t f v))
      (slope z (path x d u) (path y e u) (path t f u) d e f) u := by
  have H := (((pathDeriv x d u).cosh.mul
    (pathDeriv y e u).cosh).mul (pathDeriv t f u).cosh)
  have ha := ((hasDerivAt_const u z).div H (by simp only [Pi.mul_apply]; positivity)).arsinh
  refine ha.congr_deriv ?_
  simp only [slope, msg, tanh_eq_sinh_div_cosh, sinh_arsinh, cosh_arsinh,
    Pi.mul_apply, Pi.div_apply, smul_eq_mul]
  field_simp
  ring

private theorem globalSq {F F' : ℝ → ℝ} {K : ℝ}
    (hf : ∀ u, HasDerivAt F (F' u) u) (hk : ∀ u, (F' u)^2 ≤ K) :
    (F 1 - F 0)^2 ≤ K := by
  obtain ⟨v,_,hv⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one
    (continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt).continuousOn
    (fun u _ => hf u)
  simpa [hv] using hk v

private theorem slopeSq (z x y t d e f : ℝ) :
    (slope z x y t d e f)^2 ≤
      (tanh (msg z x y t)^2 * (tanh x^2 + tanh y^2 + tanh t^2)) *
      (d^2+e^2+f^2) := by
  unfold slope
  rw [mul_pow, neg_sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [sq_nonneg (tanh x*e-tanh y*d),
    sq_nonneg (tanh x*f-tanh t*d), sq_nonneg (tanh t*e-tanh y*f)]

theorem binary (h : Range L b) {z : ℝ} (hz : z^2 ≤ L) (x y X Y : ℝ) :
    (msg z X Y 0 - msg z x y 0)^2 ≤ b*((X-x)^2 + (Y-y)^2) := by
  have H := globalSq (along z x y 0 (X-x) (Y-y) 0)
    (K := b*((X-x)^2 + (Y-y)^2)) (fun u => by
      simp only [path, mul_zero, add_zero]
      apply (slopeSq _ _ _ _ _ _ _).trans
      simp only [tanh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      exact mul_le_mul_of_nonneg_right (pairBound h hz _ _ 0) (by positivity))
  simpa [path] using H

private theorem chargeLipschitz (x X : ℝ) :
    (charge X - charge x)^2 ≤ 4*(X-x)^2 := by
  have ha (u : ℝ) : HasDerivAt (fun v => charge (path x (X-x) v))
      (2*(tanh (path x (X-x) u)*(X-x))) u := by
    refine (((pathDeriv x (X-x) u).cosh.log (cosh_pos _).ne').const_mul 2).congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    ring
  have H := globalSq ha (K := 4*(X-x)^2) (fun u => by
    rw [mul_pow, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right (tanh_sq_lt_one
      (path x (X-x) u)).le (sq_nonneg (X-x))])
  simpa [path] using H

theorem rootBound (h : Range L b) {z : ℝ} (hz : z^2 ≤ L) (x y t X Y U : ℝ) :
    (charge (msg z X Y U) - charge (msg z x y t))^2 ≤
      6*b*((X-x)^2 + (Y-y)^2 + (U-t)^2) := by
  have pairs (i j k : ℝ) : tanh (msg z i j k)^2 *
      (tanh i^2 + tanh j^2 + tanh k^2) ≤ 3*b/2 := by
    have a := pairBound h hz i k j
    have c := pairBound h hz j k i
    rw [show msg z i k j = msg z i j k by unfold msg; ring_nf] at a
    rw [show msg z j k i = msg z i j k by unfold msg; ring_nf] at c
    linarith only [a,c,pairBound h hz i j k]
  have H := globalSq (along z x y t (X-x) (Y-y) (U-t))
    (K := 3*b/2*((X-x)^2 + (Y-y)^2 + (U-t)^2)) (fun u =>
      (slopeSq _ _ _ _ _ _ _).trans
        (mul_le_mul_of_nonneg_right (pairs _ _ _) (by positivity)))
  simp [path] at H
  apply (chargeLipschitz _ _).trans
  linarith only [H]


def straight (b : ℝ) := 2*b^3
def turn (b : ℝ) := 2*b^2+b^4
def weight (b : ℝ) := turn b / (1-straight b)
def rate (b : ℝ) := straight b + turn b * weight b
def err (L b : ℝ) (w : ℕ) := √(6*L*(b+rate b)*rate b^(w-2))

theorem constants (h : Range L b) :
    0 < weight b ∧ weight b < 1 ∧ 0 < rate b ∧ rate b < 1 ∧
    weight b = turn b + straight b * weight b := by
  have hb := h.pos
  have hs : 0 < straight b := by unfold straight; positivity
  have ht : 0 < turn b := by unfold turn; positivity
  have hu : straight b + turn b < 1 := by
    unfold straight turn
    linarith only [pow_le_pow_left₀ hb.le h.cap 2,
      pow_le_pow_left₀ hb.le h.cap 3, pow_le_pow_left₀ hb.le h.cap 4]
  have hd : 0 < 1-straight b := by linarith
  have ha : 0 < weight b := div_pos ht hd
  have hc : weight b < 1 := (div_lt_one hd).mpr (by linarith)
  have hw : weight b * (1-straight b) = turn b := div_mul_cancel₀ _ hd.ne'
  unfold rate
  exact ⟨ha,hc,by positivity,by nlinarith,by linarith⟩

/-- H n allows n further crossings horizontally. V n and Arm _ n _ allow n+1.
The flag on an arm is true when the local exit is horizontal. -/
inductive Kind where
  | H (n : ℕ)
  | V (n : ℕ)
  | Arm (hor : Bool) (n length : ℕ)
open Kind

def nextKind (hor : Bool) (n : ℕ) := if hor then H n else V n

/-- Matched subtrees. Missing inputs are zero messages. The two internal arms
have lengths at most three and two, and can be pruned independently. -/
inductive Match (L z : ℝ) : Kind → ℝ → ℝ → Prop where
  | absent (k : Kind) : Match L z k 0 0
  | stop {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r ≤ L) (g : s ≤ L) :
      Match L z (H 0) (arsinh √r) (arsinh √s)
  | horiz {n x y X Y} (l : Match L z (Arm false n 3) x X)
      (r : Match L z (Arm false n 2) y Y) :
      Match L z (H (n+1)) (msg z x y 0) (msg z X Y 0)
  | vert {n x y X Y} (l : Match L z (Arm true n 3) x X)
      (r : Match L z (Arm true n 2) y Y) :
      Match L z (V n) (msg z x y 0) (msg z X Y 0)
  | internal {n d hor x y X Y} (l : Match L z (Arm (!hor) n d) x X)
      (r : Match L z (nextKind hor n) y Y) :
      Match L z (Arm hor n (d+1)) (msg z x y 0) (msg z X Y 0)

def walk (b a c : ℝ) : ℕ → ℝ
  | 0 => 0
  | d+1 => b*(walk b c a d + a)

def budget (L b : ℝ) : Kind → ℝ
  | H n => L * rate b ^ n
  | V n => L * rate b ^ n * weight b
  | Arm hor n d => if hor then
      walk b (L*rate b^n) (L*rate b^n*weight b) d
    else walk b (L*rate b^n*weight b) (L*rate b^n) d

theorem budgetNonneg (h : Range L b) (k : Kind) : 0 ≤ budget L b k := by
  have hl := h.nonneg
  have hb := h.pos
  have hw := (constants h).1
  have hr := (constants h).2.2.1
  have hwk (d : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ walk b x y d := by
    induction d generalizing x y with
    | zero => simp [walk]
    | succ d ih => exact mul_nonneg hb.le (add_nonneg (ih y x hy hx) hx)
  cases k with
  | H | V => simp only [budget]; positivity
  | Arm hor n d => cases hor <;> simp [budget] <;> apply hwk <;> positivity

theorem sumArms (b x y : ℝ) : b*(walk b x y 3 + walk b x y 2) =
    straight b * y + turn b * x := by
  simp only [walk, straight, turn]
  ring

theorem horStep (L b : ℝ) (n : ℕ) :
    b*(budget L b (Arm false n 3)+budget L b (Arm false n 2)) =
      budget L b (H (n+1)) := by
  simp [budget, sumArms, pow_succ]
  unfold rate
  ring

theorem vertStep (h : Range L b) (n : ℕ) :
    b*(budget L b (Arm true n 3)+budget L b (Arm true n 2)) =
      budget L b (V n) := by
  simp [budget, sumArms]
  linarith only [congrArg (fun x => L*rate b^n*x) (constants h).2.2.2.2]

theorem matchedBound (h : Range L b) {z : ℝ} (hz : z^2 ≤ L)
    {k : Kind} {x X : ℝ} (m : Match L z k x X) :
    (X-x)^2 ≤ budget L b k := by
  have step {i j : Kind} {x y X Y : ℝ}
      (p : (X-x)^2 ≤ budget L b i) (q : (Y-y)^2 ≤ budget L b j) :
      (msg z X Y 0 - msg z x y 0)^2 ≤ b*(budget L b i + budget L b j) :=
    (binary h hz _ _ _ _).trans (mul_le_mul_of_nonneg_left (add_le_add p q) h.pos.le)
  induction m with
  | absent k => simpa using budgetNonneg h k
  | stop hr hs p q => simpa [budget] using terminal hs hr q p
  | horiz _ _ ih ik => exact (step ih ik).trans_eq (horStep L b _)
  | vert _ _ ih ik => exact (step ih ik).trans_eq (vertStep h _)
  | @internal n d hor x y X Y _ _ ih ik =>
    apply (step ih ik).trans_eq
    cases hor <;> simp [budget,nextKind,walk]

/-- One matched deletion with w-1 horizontal steps to the cut-off. -/
theorem deletion (h : Range L b) {z : ℝ} (hz : z^2 ≤ L)
    {w : ℕ} {x y t X Y U : ℝ}
    (l : Match L z (Arm false (w-2) 3) x X)
    (r : Match L z (Arm false (w-2) 2) y Y)
    (d : Match L z (H (w-2)) t U) :
    |charge (msg z X Y U) - charge (msg z x y t)| ≤ err L b w := by
  have g := add_le_add (add_le_add (matchedBound h hz l) (matchedBound h hz r))
    (matchedBound h hz d)
  have p := (rootBound h hz x y t X Y U).trans (mul_le_mul_of_nonneg_left g
    (show 0 ≤ 6*b by have := h.pos; positivity))
  unfold err
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  apply p.trans_eq
  have e := horStep L b (w-2)
  rw [show budget L b (H (w-2+1)) = L*rate b^(w-2)*rate b by
    rw [budget,pow_succ,mul_assoc]] at e
  rw [show budget L b (H (w-2)) = L*rate b^(w-2) from rfl]
  linarith only [e]


/-- The paired log increments at one level for a base and a lifted deletion. -/
inductive LogPair (L z : ℝ) (w : ℕ) : ℝ → ℝ → Prop where
  | root {x y t X Y U : ℝ} (l : Match L z (Arm false (w-2) 3) x X)
      (r : Match L z (Arm false (w-2) 2) y Y)
      (d : Match L z (H (w-2)) t U) :
      LogPair L z w (charge (msg z x y t)) (charge (msg z X Y U))

/-! Comparing ordered recursions in integer coordinates. -/
namespace Geometry
open scoped Classical

structure Port where
  x : ℤ
  y : ℤ
  hor : Bool
  plus : Bool

def side (p : Port) (s : Bool) : Port := ⟨p.x,p.y,!p.hor,s⟩
def opp (p : Port) : Port := {p with plus := !p.plus}
def across (p : Port) : Port :=
  let d := if p.plus then 1 else -1
  ⟨if p.hor then p.x+d else p.x, if p.hor then p.y else p.y+d, p.hor, !p.plus⟩

@[simp] theorem back (p : Port) : across (across p) = p := by
  obtain ⟨x,y,h,s⟩ := p
  cases h <;> cases s <;> simp [across]

@[simp] theorem again (p : Port) (s : Bool) : side (side p s) p.plus = p := by
  simp [side]
@[simp] theorem other (p : Port) (s : Bool) : side (side p s) (!p.plus) = opp p := by
  simp [side,opp]
@[simp] theorem opposite (p : Port) (s : Bool) : opp (side p s) = side p (!s) := rfl

def present (w : ℕ) (A : Port → Prop) (l : List Port) (p : Port) :=
  A p ∧ ∀ q ∈ l, (w:ℤ) ∣ p.x-q.x → p.y = q.y → p.hor = q.hor → p.plus ≠ q.plus

def before (l : List Port) (p : Port) (s : Bool) :=
  if s then p::l else side p true::p::l
def last (l : List Port) (p : Port) := side p false::side p true::p::l

/-- Missing ports contribute zero. The external edge is last. Fuel at least
the number of vertices suffices because each actual step deletes its parent. -/
def run (w : ℕ) (A : Port → Prop) (z : ℝ) : ℕ → List Port → Port → ℝ
  | 0, _, _ => 0
  | f+1, l, p =>
    if present w A l p then
      msg z (run w A z f (before l p true) (side p true))
        (run w A z f (before l p false) (side p false))
        (run w A z f (last l p) (across p))
    else 0

variable {w W n f : ℕ} {A B : Port → Prop} {l : List Port} {p : Port} {z : ℝ}

theorem gone (hm : p ∈ l) : run w A z f l p = 0 := by
  have ha : ¬present w A l p :=
    fun h => h.2 p hm (by simp) rfl rfl rfl
  cases f <;> simp [run,ha]

theorem bounded (hz : 0 ≤ z) (hz' : z^2 ≤ L) (w : ℕ) (A : Port → Prop) (f : ℕ)
    (l : List Port) (p : Port) :
    ∃ r, 0 ≤ r ∧ r ≤ L ∧ run w A z f l p = arsinh √r := by
  have z0 : 0 ≤ L := (sq_nonneg z).trans hz'
  have zero : ∃ r, 0 ≤ r ∧ r ≤ L ∧ (0:ℝ) = arsinh √r := ⟨0,le_rfl,z0,by simp⟩
  cases f with
  | zero => exact zero
  | succ f =>
    rw [run]
    split
    · suffices ∀ x y t, ∃ r, 0 ≤ r ∧ r ≤ L ∧ msg z x y t = arsinh √r from this _ _ _
      intro x y t
      have h : 1 ≤ cosh x * cosh y * cosh t :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_cosh _) (one_le_cosh _)) (one_le_cosh _)
      have nn : 0 ≤ z/(cosh x*cosh y*cosh t) := by positivity
      exact ⟨_,sq_nonneg _,(pow_le_pow_left₀ nn (div_le_self hz h) 2).trans hz',
        by rw [sqrt_sq nn]; rfl⟩
    · exact zero

/-- n is the number of further horizontal crossings before stopping. -/
def Window (w n : ℕ) (l : List Port) (p : Port) : Prop :=
  p.x.natAbs+n < w ∧ ∀ q ∈ l, (p.x-q.x).natAbs+n < w

theorem test (hw : w ≤ W) (h : Window w n l p) :
    present W A l p ↔ A p ∧ p ∉ l := by
  constructor
  · intro ha
    exact ⟨ha.1,fun hp => ha.2 p hp (by simp) rfl rfl rfl⟩
  · rintro ⟨ha,hp⟩
    refine ⟨ha,fun q hq dv dy dh ds => ?_⟩
    have u := h.2 q hq
    have dx : p.x-q.x = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by omega)
    have eq : p = q := by
      obtain ⟨x,y,a,b⟩ := p
      obtain ⟨X,Y,c,d⟩ := q
      simp only [Port.mk.injEq]
      exact ⟨sub_eq_zero.mp dx,dy,dh,ds⟩
    exact hp (eq.symm ▸ hq)

theorem nextSide (h : Window w n l p) (s : Bool) :
    Window w n (before l p s) (side p s) := by
  have hn : n < w := by have := h.1; omega
  refine ⟨h.1,?_⟩
  cases s <;> simp [before,side,hn] <;> exact h.2

theorem nextAcross (h : Window w (n+1) l p) :
    Window w (if p.hor then n else n+1) (last l p) (across p) := by
  have a := h.1
  constructor
  · simp only [across]
    split_ifs <;> omega
  · intro q hq
    have d : (p.x-q.x).natAbs+(n+1) < w := by
      simp only [last,List.mem_cons] at hq
      rcases hq with rfl|rfl|rfl|hmem
      · simp [side]; omega
      · simp [side]; omega
      · simp; omega
      · exact h.2 _ hmem
    simp only [across]
    split_ifs <;> omega


def entry (h : Bool) (n : ℕ) := if h then H (n+1) else V n

/-- Local reasons why the recursion below a port has a particular shape.
n+1 horizontal steps remain. In an arm, s is the only possible onward side. -/
inductive Request (p : Port) (l : List Port) (n : ℕ) : Kind → Prop where
  | enter (backEdge : across p ∈ l) : Request p l n (entry p.hor n)
  | arm (s : Bool) (d : ℕ) (prev : side p (!s) ∈ l) (cap : d ≤ 2)
      (tip : d = 0 → side p s ∈ l) (short : d = 1 → opp p ∈ l) :
      Request p l n (Arm p.hor n (d+1))

theorem sideReq (p : Port) (l : List Port) (n : ℕ) (s : Bool) :
    Request (side p s) (before l p s) n (Arm (!p.hor) n (if s then 3 else 2)) := by
  cases s
  · exact Request.arm (!p.plus) 1 (by simp [before]) (by decide)
      (by simp) (by simp [before])
  · exact Request.arm (!p.plus) 2 (by simp [before]) (by decide)
      (by simp) (by simp)

theorem extendReq (s : Bool) {d : ℕ} (prev : side p (!s) ∈ l)
    (cap : d+1 ≤ 2) (short : d+1 = 1 → opp p ∈ l) :
    Request (side p s) (before l p s) n (Arm (!p.hor) n (d+1)) := by
  refine Request.arm (!p.plus) d ?_ (by omega) ?_ ?_
  · cases s <;> simp [before]
  · intro h
    have hs := short (by omega)
    cases s <;> simp [before,hs]
  · intro _
    cases s <;> simp_all only [before, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons] <;> tauto

theorem through (s : Bool) (prev : side p (!s) ∈ l) (ha : present w A l p) :
    run w A z (f+1) l p = msg z (run w A z f (before l p s) (side p s))
      (run w A z f (last l p) (across p)) 0 := by
  rw [run,if_pos ha]
  have g : ∀ t, run w A z f (before l p t) (side p (!s)) = 0 := by
    intro t
    exact gone (by cases t <;> simp [before,prev])
  cases s
  · rw [show side p true = side p (!false) from rfl, g]
    unfold msg
    ring_nf
  · rw [show side p false = side p (!true) from rfl, g]
    unfold msg
    ring_nf

def Good (L z : ℝ) (w W : ℕ) (A B : Port → Prop) (f : ℕ) :=
  ∀ {n l p k}, Window w (n+1) l p → Request p l n k →
    Match L z k (run w A z f l p) (run W B z f l p)

theorem crossMatch (hz : 0 ≤ z) (hz' : z^2 ≤ L) (ih : Good L z w W A B f)
    (h : Window w (n+1) l p) :
    Match L z (nextKind p.hor n)
      (run w A z f (last l p) (across p)) (run W B z f (last l p) (across p)) := by
  have hw := nextAcross h
  have backMem : across (across p) ∈ last l p := by simp [last]
  cases hp : p.hor with
  | false =>
    simp only [hp,Bool.false_eq_true,↓reduceIte] at hw
    simpa [entry,nextKind,show (across p).hor = false from hp] using
      ih hw (.enter backMem)
  | true =>
    simp only [hp,↓reduceIte] at hw
    cases n with
    | zero =>
      obtain ⟨r,hr,hr',er⟩ := bounded hz hz' w A f (last l p) (across p)
      obtain ⟨s,hs,hs',es⟩ := bounded hz hz' W B f (last l p) (across p)
      rw [er,es]
      exact Match.stop hr hs hr' hs'
    | succ n =>
      simpa [entry,nextKind,show (across p).hor = true from hp] using
        ih hw (.enter backMem)

theorem shapes (hz : 0 ≤ z) (hz' : z^2 ≤ L) (hw : w ≤ W)
    (agree : ∀ q : Port, q.x.natAbs < w → (A q ↔ B q)) (f : ℕ) :
    Good L z w W A B f := by
  induction f with
  | zero =>
    intro n l p k _ _
    exact Match.absent k
  | succ f ih =>
    intro n l p k win req
    have e : present w A l p ↔ present W B l p := by
      rw [test le_rfl win,test hw win,agree p (by have := win.1; omega)]
    by_cases ha : present w A l p
    · have hb := e.mp ha
      cases req with
      | enter backEdge =>
        have left := ih (nextSide win true) (sideReq p l n true)
        have right := ih (nextSide win false) (sideReq p l n false)
        have gm : across p ∈ last l p := by simp [last,backEdge]
        rw [run,if_pos ha,run,if_pos hb,
          gone (A:=A) gm, gone (A:=B) gm]
        cases hp : p.hor <;> rw [hp] at left right
        · exact Match.vert left right
        · exact Match.horiz left right
      | arm s d prev cap tip short =>
        rw [through s prev ha,through s prev hb]
        refine Match.internal ?_ (crossMatch hz hz' ih win)
        cases d with
        | zero =>
          have hm : side p s ∈ before l p s := by
            have ht := tip rfl
            cases s <;> simp [before,ht]
          rw [gone hm,gone hm]
          exact Match.absent _
        | succ d => exact ih (nextSide win s) (extendReq s prev cap short)
    · rw [run,if_neg ha,run,if_neg (mt e.mpr ha)]
      exact Match.absent _

/-- Use integer columns relative to the lift currently being deleted. A seam
column is a multiple of w. Earlier levels have already lost every seam east port. -/
def baseMask (m w i : ℕ) (p : Port) : Prop :=
  0 ≤ p.y ∧ p.y ≤ m ∧
  (p.hor = false → if p.plus then p.y < m else 0 < p.y) ∧
  (p.hor = true → p.plus = true → (w:ℤ) ∣ p.x → (i:ℤ) ≤ p.y)

/-- At level i, copies before j are already absent. -/
def liftMask (m w i k j : ℕ) (p : Port) : Prop :=
  baseMask m w i p ∧
    (p.hor = true → p.plus = true → p.y = i → (w:ℤ) ∣ p.x →
      (j:ℤ) ≤ (p.x / w + j) % k)

def mark (i : ℕ) : Port := ⟨0,i,true,true⟩

theorem maskAgree {k j : ℕ} (m w i : ℕ) (hj : j < k)
    (q : Port) (h : q.x.natAbs < w) :
    baseMask m w i q ↔ liftMask m w i k j q := by
  refine ⟨fun hv => ⟨hv, fun _ _ _ hd => ?_⟩, And.left⟩
  have e : q.x = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa)
  rw [e,Int.zero_ediv,zero_add,Int.emod_eq_of_lt (by omega) (by omega)]

def baseCharge (z : ℝ) (m w k i : ℕ) :=
  charge (run w (baseMask m w i) z ((4*m+2)*(k*w)+1) [] (mark i))
def liftCharge (z : ℝ) (m w k i j : ℕ) :=
  charge (run (k*w) (liftMask m w i k j) z ((4*m+2)*(k*w)+1) [] (mark i))

theorem seam (hz : 0 ≤ z) (hz' : z^2 ≤ L) {m w k i j : ℕ}
    (hw : 4 ≤ w) (hi : i ≤ m) (hj : j < k) :
    LogPair L z w (baseCharge z m w k i) (liftCharge z m w k i j) := by
  have hk : w ≤ k*w := by nlinarith
  have win : Window w (w-2+1) [] (mark i) := by
    simp [Window,mark]
    omega
  have hbase : present w (baseMask m w i) [] (mark i) := by
    simp [present,baseMask,mark,hi]
  have hlift : present (k*w) (liftMask m w i k j) [] (mark i) := by
    rw [test hk win,← maskAgree m w i hj _ (by simp [mark]; omega),← test le_rfl win]
    exact hbase
  have ih : Good L z w (k*w) (baseMask m w i) (liftMask m w i k j) ((4*m+2)*(k*w)) :=
    shapes hz hz' hk (maskAgree m w i hj) ((4*m+2)*(k*w))
  unfold baseCharge liftCharge
  rw [run,if_pos hbase,run,if_pos hlift]
  exact LogPair.root (ih (nextSide win true) (sideReq _ _ _ true))
    (ih (nextSide win false) (sideReq _ _ _ false)) (crossMatch hz hz' ih win)

/-- Equalities for the two log partition functions obtained by telescoping.
The common cut log partition function c may depend on m,w and activity. -/
def CutFormula (z : ℝ) (m w k : ℕ) (s t : ℝ) : Prop :=
  ∃ c : ℝ, s = c + ∑ i : Fin (m+1), baseCharge z m w k i ∧
    t = k*c + ∑ i : Fin (m+1), ∑ j : Fin k, liftCharge z m w k i j

end Geometry

/-- The finite combinatorial input. After cutting there are k copies, with common
log partition function c. For each level i the lifted deletions are indexed by j. -/
def Cuts (L z : ℝ) (m w k : ℕ) (small big : ℝ) : Prop :=
  ∃ (c : ℝ) (f : Fin (m+1) → ℝ) (g : Fin (m+1) → Fin k → ℝ),
    small = c + ∑ i, f i ∧ big = k*c + ∑ i, ∑ j, g i j ∧
    ∀ i j, LogPair L z w (f i) (g i j)

theorem cutMatch {z : ℝ} (hz : 0 ≤ z) (hz' : z^2 ≤ L)
    {m w k : ℕ} {s t : ℝ} (hw : 4 ≤ w) (cut : Geometry.CutFormula z m w k s t) :
    Cuts L z m w k s t := by
  obtain ⟨c,hs,ht⟩ := cut
  exact ⟨c, (fun i => Geometry.baseCharge z m w k i),
    (fun i j => Geometry.liftCharge z m w k i j), hs, ht,
    fun i j => Geometry.seam hz hz' hw (Nat.le_of_lt_succ i.isLt) j.isLt⟩

theorem coverBound (h : Range L b) {z : ℝ} (hz : z^2 ≤ L)
    {m w k : ℕ} {s t : ℝ} (cut : Cuts L z m w k s t) :
    |k*s-t| ≤ k*((m+1:ℝ)*err L b w) := by
  obtain ⟨c,f,g,rfl,rfl,hg⟩ := cut
  have d (i : Fin (m+1)) (j : Fin k) : |f i - g i j| ≤ err L b w := by
    rw [abs_sub_comm]
    suffices ∀ {a c : ℝ}, LogPair L z w a c → |c - a| ≤ err L b w from this (hg i j)
    intro a c hh
    cases hh with
    | root l r p => exact deletion h hz l r p
  rw [mul_add, add_sub_add_left_eq_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ = |∑ i, ∑ j, (f i - g i j)| := by
      simp [Finset.sum_sub_distrib]
    _ ≤ ∑ _i : Fin (m+1), ∑ _j : Fin k, err L b w := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun i _ => ?_
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => d i j)
    _ = _ := by simp; ring

open Matrix
-- Generalized from the spectral argument in base/lean/Strip.lean.
theorem moment {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : A.IsHermitian) {w : ℕ} (hw : Even w) :
    (A ^ w).trace = ∑ i, |h.eigenvalues i| ^ w := by
  conv_lhs =>
    rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
        trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  simp only [RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq, Pi.pow_apply, hw.pow_abs]

/-- Z is the partition function, r the column spectral radius, B the cylinder
log growth per unit length, P the free pressure per port. -/
structure Data (z : ℝ) where
  hz0 : 0 ≤ z
  Z : ℕ → ℕ → ℝ
  r : ℕ → ℝ
  B : ℕ → ℝ
  P : ℝ
  pos : ∀ m, 0 < m → 0 < r m
  spectrum : ∀ m, 0 < m →
    ∃ (A : Matrix (Fin (3^m)) (Fin (3^m)) ℝ) (h : A.IsHermitian),
      (∀ i, |h.eigenvalues i| ≤ r m) ∧ (∃ i, |h.eigenvalues i| = r m) ∧
      ∀ w, 4 ≤ w → Z m w = (A^w).trace
  cuts : ∀ m w k, 0 < m → 4 ≤ w → 0 < k →
    Geometry.CutFormula z m w k (log (Z m w)) (log (Z m (k*w)))
  free : Tendsto (fun m : ℕ => log (r m) / m) atTop (𝓝 (4*P))
  cylinders : ∀ w, 4 ≤ w → Tendsto (fun m : ℕ => log (Z m w) / m) atTop (𝓝 (B w))

variable {z : ℝ} (D : Data z)

theorem traceLog {m w : ℕ} (hm : 0 < m) (hw : 4 ≤ w) (he : Even w) :
    w*log (D.r m) ≤ log (D.Z m w) ∧
    log (D.Z m w) ≤ m*log 3 + w*log (D.r m) ∧
    log (D.Z m (w+2)) ≤ 2*log (D.r m) + log (D.Z m w) := by
  obtain ⟨A,h,dom,att,tr⟩ := D.spectrum m hm
  have hr := D.pos m hm
  have bounds (j : ℕ) (hj : 4 ≤ j) (ej : Even j) :
      D.r m ^ j ≤ D.Z m j ∧ D.Z m j ≤ (3:ℝ)^m * D.r m ^ j := by
    rw [tr j hj, moment h ej]
    constructor
    · obtain ⟨u,hu⟩ := att
      rw [← hu]
      exact Finset.single_le_sum (f := fun i => |h.eigenvalues i|^j)
        (fun i _ => by positivity) (Finset.mem_univ u)
    · simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => |h.eigenvalues i|^j)
        (D.r m ^ j) (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (dom i) j)
  have he' : Even (w+2) := he.add (by decide)
  have hw' : 4 ≤ w+2 := by omega
  obtain ⟨l,u⟩ := bounds w hw he
  have p := (pow_pos hr w).trans_le l
  have ratio : D.Z m (w+2) ≤ D.r m ^ 2 * D.Z m w := by
    rw [tr _ hw', tr _ hw, moment h he', moment h he, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [add_comm w, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (dom i) 2)
      (by positivity)
  have q := (pow_pos hr _).trans_le (bounds _ hw' he').1
  have tl := log_le_log (pow_pos hr w) l
  have tu := log_le_log p u
  have tt := log_le_log q ratio
  rw [log_pow] at tl
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at tu
  rw [log_mul (by positivity) p.ne', log_pow, Nat.cast_ofNat] at tt
  exact ⟨tl,tu,tt⟩

theorem finiteHeight (h : Range L b) (hz : z^2 ≤ L)
    {m w : ℕ} (hm : 0 < m) (hw : 4 ≤ w) (he : Even w) :
    log (D.Z m w) - w*log (D.r m) ≤ (m+1:ℝ)*err L b w := by
  by_contra! bad
  obtain ⟨k,hk⟩ := exists_nat_gt (m*log 3 /
    (log (D.Z m w) - w*log (D.r m) - (m+1:ℝ)*err L b w))
  have hp := sub_pos.mpr bad
  have hk' : 0 < k := by
    have : 0 < (k:ℝ) := by
      have : 0 < log 3 := log_pos (by norm_num)
      exact lt_of_le_of_lt (by positivity) hk
    exact_mod_cast this
  have hu := (traceLog D hm (w := k*w) (by nlinarith) (he.mul_left k)).2.1
  rw [Nat.cast_mul] at hu
  have hh := (le_abs_self _).trans (coverBound h hz (cutMatch D.hz0 hz hw (D.cuts m w k hm hw hk')))
  linarith only [hu,hh,(div_lt_iff₀ hp).mp hk]


def excess (w : ℕ) := D.B w - 4*w*D.P
def lower (w : ℕ) := (D.B (w+2)-D.B w)/8
def upper (w : ℕ) := D.B (w+2)/(4*((w:ℝ)+2))

theorem bulk (h : Range L b) (hz : z^2 ≤ L)
    {w : ℕ} (hw : 4 ≤ w) (he : Even w) :
    0 ≤ excess D w ∧ excess D w ≤ err L b w ∧ excess D (w+2) ≤ excess D w := by
  have e := (D.cylinders w hw).sub (D.free.const_mul (w:ℝ))
  have r := (D.free.const_mul (2:ℝ)).add (D.cylinders w hw)
  have u : Tendsto (fun m : ℕ => err L b w + err L b w / m) atTop (𝓝 (err L b w)) := by
    have t : Tendsto (fun m : ℕ => err L b w / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using t.const_add (err L b w)
  unfold excess
  rw [show 4*(w:ℝ)*D.P = w*(4*D.P) by ring]
  refine ⟨ge_of_tendsto e ?_, le_of_tendsto_of_tendsto e u ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have a := (traceLog D hm hw he).1
    simp only [mul_div_assoc',← sub_div]
    exact div_nonneg (sub_nonneg.mpr a) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have a := finiteHeight D h hz hm hw he
    simp only [mul_div_assoc',← sub_div]
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith only [a]
  · have comp : D.B (w+2) ≤ 2*(4*D.P) + D.B w := by
      apply le_of_tendsto_of_tendsto (D.cylinders _ (by omega)) r
      filter_upwards [eventually_gt_atTop 0] with m hm
      simp only [mul_div_assoc',← add_div]
      exact div_le_div_of_nonneg_right (traceLog D hm hw he).2.2 (by positivity)
    push_cast
    linarith only [comp]

/-- The actual difference and periodic endpoints, with their individual errors
and a bound on the whole width. -/
theorem bracket (h : Range L b) (hz : z^2 ≤ L)
    {w : ℕ} (hw : 4 ≤ w) (he : Even w) :
    lower D w ≤ D.P ∧ D.P ≤ upper D w ∧
    D.P - lower D w ≤ err L b w / 8 ∧
    upper D w - D.P ≤ err L b (w+2) / (4*((w:ℝ)+2)) ∧
    upper D w - lower D w ≤ err L b w / 8 := by
  obtain ⟨_,p,q⟩ := bulk D h hz hw he
  obtain ⟨a,c,_⟩ := bulk D h hz (w := w+2) (by omega) (he.add (by decide))
  unfold excess at p q a c
  push_cast at p q a c
  have hp : (0:ℝ) < 4*((w:ℝ)+2) := by positivity
  unfold lower upper
  refine ⟨by linarith, (le_div_iff₀ hp).mpr (by linarith), by linarith, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [c]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left p hp.le,
      mul_le_mul_of_nonneg_left a (Nat.cast_nonneg w)]

theorem four : Range 4 (1/2) := by constructor <;> norm_num
theorem one : Range 1 (53/250) := by constructor <;> norm_num
theorem extra : Range (1822500/389017) (27/50) := by constructor <;> norm_num

theorem errFour {w : ℕ} (hw : 4 ≤ w) (he : Even w) :
    err 4 (1/2) w / 8 ≤ (43/64)^(w/2) := by
  have hr : rate (1/2) = 43/64 := by norm_num [rate,straight,turn,weight]
  unfold err
  rw [hr,div_le_iff₀ (by norm_num), sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow,← pow_mul, show w/2*2 = w-2+2 by
    obtain ⟨j,hj⟩ := he
    omega, pow_add]
  linarith only [show 0 ≤ (43/64:ℝ)^(w-2) by positivity]

theorem errOne {w : ℕ} (hw : 4 ≤ w) :
    err 1 (53/250) w / 8 ≤ (1/6)^(w-1) := by
  have hr : rate (53/250) ≤ (1/6)^2 := by norm_num [rate,straight,turn,weight]
  have hq := (constants one).2.2.1
  unfold err
  rw [div_le_iff₀ (by norm_num), sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow,← pow_mul, show (w-1)*2 = 2*(w-2) + 2 by omega, pow_add, pow_mul]
  have hc : 6*1*(53/250+rate (53/250)) ≤ 64*(1/6)^2 := by linarith only [hr]
  have hu := mul_le_mul hc (pow_le_pow_left₀ hq.le hr (w-2)) (by positivity) (by norm_num)
  linarith only [hu]

theorem uniformFour (D4 : Data z) (hz : z^2 ≤ 4)
    {w : ℕ} (hw : 4 ≤ w) (he : Even w) :
    lower D4 w ≤ D4.P ∧ D4.P ≤ upper D4 w ∧
    upper D4 w - lower D4 w ≤ (43/64)^(w/2) := by
  obtain ⟨p,q,_,_,r⟩ := bracket D4 four hz hw he
  exact ⟨p,q,r.trans (errFour hw he)⟩

theorem uniformOne (D1 : Data z) (hz : z^2 ≤ 1)
    {w : ℕ} (hw : 4 ≤ w) (he : Even w) :
    lower D1 w ≤ D1.P ∧ D1.P ≤ upper D1 w ∧
    upper D1 w - lower D1 w ≤ (1/6)^(w-1) := by
  obtain ⟨p,q,_,_,r⟩ := bracket D1 one hz hw he
  exact ⟨p,q,r.trans (errOne hw)⟩

#print axioms Geometry.seam
#print axioms bracket
#print axioms uniformFour
#print axioms uniformOne
#print axioms extra

end Octagon

