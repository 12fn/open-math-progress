import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt

namespace L96
noncomputable section
def minor3 (a b c d e f g h i : ℝ) :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def det4 (a b c d e f g h i j k l m n o p : ℝ) :=
  a*minor3 f g h j k l n o p - b*minor3 e g h i k l m o p
  + c*minor3 e f h i j l m n p - d*minor3 e f g i j k m n o
-- s=1 on the even space, s=-1 on the odd space.
def chi (s L a b c d : ℝ) := det4
  (L+1) (-d) (s*d) (s*(c-b))
  (d-c) (L+1) (-a) (s*a)
  b (a-d) (L+1) (-b)
  (-s*c) c (b-a) (L+1)
def branchChi (s L t e x y : ℝ) :=
  chi s L ((t+e)/2+x) ((t-e)/2+y) ((t+e)/2-x) ((t-e)/2-y)

def plus (L t D M N K S T : ℝ) :=
  L^4 + 4*L^3 + (6+3*M+3*D/2-t^2/2)*L^2
  + (4+(6-t)*M-5*N+3*D-5*t*D/2-t^2+t^3/2)*L
  + (1+(3+D-t-t^2)*M-5*N+4*T+8*S+3*D/2-D^2-4*t*K
    -5*t*D/2-t^2/2+t^2*D+t^3/2)
def minus (L t D M N S : ℝ) :=
  L^4 + 4*L^3 + (6+M+5*D/2+t^2/2)*L^2
  + (4+(2-t)*M+7*N+5*D+3*t*D/2+t^2+t^3/2)*L
  + (1+(1-9*D/2-t-t^2/2)*M+(7+t)*N+2*M^2-6*S+5*D/2+17*D^2/8
    +3*t*D/2+t^2/2-t^2*D/4+t^3/2+t^4/8)
set_option maxHeartbeats 3000000
theorem plus_expand (L t e x y : ℝ) :
    branchChi 1 L t e x y = plus L t (e^2) (x^2+y^2) (e*(x^2-y^2))
      (e*(x*y)) ((x*y)^2) (x*y*(x^2-y^2)) := by
  unfold branchChi chi det4 minor3 plus
  ring
theorem minus_expand (L t e x y : ℝ) :
    branchChi (-1) L t e x y = minus L t (e^2) (x^2+y^2) (e*(x^2-y^2)) ((x*y)^2) := by
  unfold branchChi chi det4 minor3 minus
  ring

def D (t : ℝ) := (t-1)^2+1
def H (t : ℝ) := (t+1)/(2*(t-2))
def A (t : ℝ) := (t+1)*(-40+104*t-100*t^2+48*t^3-8*t^4)
def B (t : ℝ) := (t+3)*(41-88*t+84*t^2-40*t^3+8*t^4)
def CA (L t : ℝ) :=
  (t-2)^2*(L^4+4*L^3)+(t-2)*((-12+15*t-8*t^2+4*t^3)*L^2+
    (2+20*t-36*t^2+28*t^3-8*t^4)*L)+A t
def CB (L t : ℝ) :=
  (t-2)^2*(L^4+4*L^3)+(t-2)*((-20+21*t-12*t^2+4*t^3)*L^2+
    (-38+40*t-8*t^2-12*t^3+8*t^4)*L)+B t

theorem spectrum (L t e x y : ℝ) (ht : t-2 ≠ 0)
    (he : e^2=D t) (hx : x^2=H t*(D t+(t-1)*e)) (hy : y=(1-t+e)*x) :
    (t-2)^2 * branchChi 1 L t e x y = CA L t ∧
    (t-2)^2 * branchChi (-1) L t e x y = CB L t := by
  have hxy : x*y = e*H t := by
    rw [hy, show x*((1-t+e)*x) = (1-t+e)*x^2 by ring,hx,← he]
    have eq : (1-t+e)*(H t*(e^2+(t-1)*e)) = e*H t*(e^2-(t-1)^2) := by ring
    rw [eq,he]
    unfold D
    ring
  have yy : y^2 = H t*(D t-(t-1)*e) := by
    calc y^2 = (1-t+e)*(x*y) := by rw [hy]; ring
         _ = H t*(e^2-(t-1)*e) := by rw [hxy]; ring
         _ = _ := by rw [he]
  have hm : x^2+y^2 = 2*H t*D t := by rw [hx, yy]; ring
  have hn : e*(x^2-y^2) = 2*(t-1)*H t*D t := by rw [hx,yy,← he]; ring
  have hk : e*(x*y) = D t*H t := by rw [hxy,← he]; ring
  have hs : (x*y)^2 = D t*(H t)^2 := by rw [hxy,← he]; ring
  have hu : x*y*(x^2-y^2) = 2*(t-1)*D t*(H t)^2 := by rw [hxy,hx,yy,← he]; ring
  rw [plus_expand,minus_expand,hm,hn,hk,hs,hu,he]
  constructor
  · unfold plus CA A H D
    field_simp
    ring
  · unfold minus CB B H D
    field_simp
    ring

theorem critical (L e x y : ℝ) (he : e^2 = 17) (hx : x^2 = (17-4*e)/5)
    (hy : y=(4+e)*x) :
    branchChi 1 L (-3) e x y = L^4+4*L^3+237/5*L^2+1786/5*L+6392/25 ∧
    branchChi (-1) L (-3) e x y = L^4+4*L^3+299/5*L^2-742/5*L := by
  obtain ⟨a,b⟩ := spectrum L (-3) e x y (by norm_num)
    (by rw [he]; unfold D; norm_num)
    (by rw [hx]; unfold H D; ring)
    (by rw [hy]; ring)
  constructor
  · apply mul_left_cancel₀ (show ((-3:ℝ)-2)^2 ≠ 0 by norm_num)
    rw [a]
    unfold CA A
    ring
  · apply mul_left_cancel₀ (show ((-3:ℝ)-2)^2 ≠ 0 by norm_num)
    rw [b]
    unfold CB B
    ring


def forcing (t : ℝ) := 2*t+3/(t-2)
def eq4 (a b c d F : ℝ) : Prop :=
  d*(b-c)-a+F=0 ∧ a*(c-d)-b+F=0 ∧ b*(d-a)-c+F=0 ∧ c*(a-b)-d+F=0

theorem parent (t e x y : ℝ) (ht : t-2 ≠ 0)
    (he : e^2=D t) (hx : x^2=H t*(D t+(t-1)*e)) (hy : y=(1-t+e)*x) :
    eq4 ((t+e)/2+x) ((t-e)/2+y) ((t+e)/2-x) ((t-e)/2-y) (forcing t) := by
  unfold eq4
  rw [hy]
  have ep : e^3 = e*D t := by rw [← he]; ring
  repeat' apply And.intro
  all_goals
    ring_nf
    rw [hx]
    ring_nf
    simp only [ep,he]
    unfold forcing H D
    field_simp
    ring

theorem unique (t e x y : ℝ) (ht : t < -1)
    (he : e^2=D t) (hx : x^2=H t*(D t+(t-1)*e)) (hy : y=(1-t+e)*x) :
    branchChi 1 0 t e x y ≠ 0 ∧
    (branchChi (-1) 0 t e x y = 0 ↔ t = -3) ∧
    (branchChi (-1) 0 t e x y = 0 → forcing t = -33/5) := by
  have h : t-2 ≠ 0 := by linarith
  obtain ⟨a,b⟩ := spectrum 0 t e x y h he hx hy
  simp only [CA,CB,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,mul_zero,
    add_zero,zero_add] at a b
  have h1 : 0 < -t := by linarith
  have aa : A t ≠ 0 := by
    unfold A
    apply mul_ne_zero (by linarith)
    have hp : 0 < 40+104*(-t)+100*(-t)^2+48*(-t)^3+8*(-t)^4 := by positivity
    linarith
  have bb : B t = 0 ↔ t = -3 := by
    unfold B
    have hp : 0 < 41+88*(-t)+84*(-t)^2+40*(-t)^3+8*(-t)^4 := by positivity
    rw [mul_eq_zero]
    constructor
    · rintro (h'|h') <;> linarith
    · intro h'
      left
      linarith
  have eq : branchChi (-1) 0 t e x y = 0 ↔ t = -3 := by
    rw [← bb,← b,mul_eq_zero,or_iff_right (pow_ne_zero 2 h)]
  refine ⟨?_, eq, ?_⟩
  · intro ha
    rw [ha,mul_zero] at a
    exact aa a.symm
  · intro hb
    rw [eq.mp hb]
    unfold forcing
    norm_num

theorem family (t : ℝ) (ht : t < -1) :
    ∃ e x y : ℝ, 0 < e ∧ 0 < x ∧
      eq4 ((t+e)/2+x) ((t-e)/2+y) ((t+e)/2-x) ((t-e)/2-y) (forcing t) ∧
      branchChi 1 0 t e x y ≠ 0 ∧
      (branchChi (-1) 0 t e x y = 0 ↔ t = -3) ∧
      (branchChi (-1) 0 t e x y = 0 → forcing t = -33/5) := by
  let e := Real.sqrt (D t)
  have hd : 0 < D t := by unfold D; positivity
  have he : e^2 = D t := Real.sq_sqrt hd.le
  have hp : 0 < e := Real.sqrt_pos.2 hd
  have hb : 0 < (t-1)+e := by
    unfold D at he
    by_contra! h
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (show 0 ≤ e-(t-1) by linarith)]
  have hpos : 0 < H t*(D t+(t-1)*e) := by
    apply mul_pos
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · nlinarith [mul_pos hb hp]
  let x := Real.sqrt (H t*(D t+(t-1)*e))
  have hx : x^2 = H t*(D t+(t-1)*e) := Real.sq_sqrt hpos.le
  exact ⟨e,x,(1-t+e)*x,hp,Real.sqrt_pos.2 hpos,
    parent t e x _ (by linarith) he hx rfl,unique t e x _ ht he hx rfl⟩

-- Real and imaginary parts at i*w, from the two specialized polynomials.
theorem noOtherImag (w : ℝ) (hw : w ≠ 0) :
    ¬ (w^4-237/5*w^2+6392/25=0 ∧ w*(1786/5-4*w^2)=0) ∧
    ¬ (w^4-299/5*w^2=0 ∧ w*(-742/5-4*w^2)=0) := by
  constructor
  · rintro ⟨ha,hb⟩
    have eq := (mul_eq_zero.mp hb).resolve_left hw
    nlinarith [mul_nonneg (sq_nonneg w) (show 0 ≤ w^2-237/5 by linarith)]
  · rintro ⟨_,hb⟩
    have eq := (mul_eq_zero.mp hb).resolve_left hw
    nlinarith [sq_nonneg w]

theorem direction :
    0 < (13945:ℝ)/34874 ∧ 0 < (380903:ℝ)/1285356 ∧
    -((380903:ℝ)/1285356)/(13945/34874) = -2666321/3597810 := by norm_num
#print axioms spectrum
#print axioms critical
#print axioms family
#print axioms noOtherImag
#print axioms direction
end
end L96
