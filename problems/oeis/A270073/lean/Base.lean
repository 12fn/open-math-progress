import Mathlib

namespace FourSquareRefinement

def Good (n : ℕ) : Prop :=
  ∃ x y z : ℕ, ∃ w : ℤ, x ≤ y ∧ |w| ≤ z ∧ (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare ((x * y : ℤ) + 2 * z * w)

lemma orderPair (z w : ℤ) :
    ∃ c : ℕ, ∃ d : ℤ, |d| ≤ c ∧ (c : ℤ)^2 + d^2 = z^2 + w^2 ∧ (c : ℤ)*d = z*w := by
  suffices h : ∀ a b : ℤ, |b| ≤ |a| →
      ∃ c : ℕ, ∃ d : ℤ, |d| ≤ c ∧ (c : ℤ)^2 + d^2 = a^2 + b^2 ∧ (c : ℤ)*d = a*b by
    rcases le_total |w| |z| with h'|h'
    · exact h z w h'
    · rw [add_comm (z^2), mul_comm z]
      exact h w z h'
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact ⟨a.natAbs, b, by simpa, by simp, by rw [Int.natAbs_of_nonneg ha]⟩
  · refine ⟨a.natAbs, -b, by simpa, by simp, ?_⟩
    rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge ha), neg_mul_neg]


lemma ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x*y)
    (hn : (n : ℤ) = x^2+y^2+z^2+w^2) (hs : x*y+2*z*w = t^2) : Good n := by
  obtain ⟨c,d,hd,hcd,hprod⟩ := orderPair z w
  refine ⟨min x.natAbs y.natAbs, max x.natAbs y.natAbs, c, d,
    min_le_max, hd, ?_, t, ?_⟩
  · rw [add_assoc (_ + _), hcd, hn, add_assoc (x^2 + y^2)]
    rcases le_total x.natAbs y.natAbs with h|h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, add_comm (y^2) (x^2)]
  · rw [← Int.natCast_mul, min_mul_max, ← Int.natAbs_mul, Int.natAbs_of_nonneg hxy,
        mul_assoc (2 : ℤ), hprod, ← mul_assoc, hs, sq]


structure Frame where
  a : ℤ
  s : ℤ
  d : ℤ
  t : ℤ

namespace Frame

def F (p : Frame) := p.a^2+6*p.s^2-2*p.d^2-2*p.t^2
def C (p : Frame) := p.a^2+4*p.s^2+4*p.d^2
def B (p u : Frame) := p.a*u.a+4*p.s*u.s+4*p.d*u.d
def line (p u : Frame) (k : ℤ) :=
  Frame.mk (p.a*k+u.a) (p.s*k+u.s) (p.d*k+u.d) (p.t*k+u.t)
def scale (p : Frame) (e : ℤ) := Frame.mk (e*p.a) (e*p.s) (e*p.d) (e*p.t)

lemma ofFrame {n : ℕ} {p : Frame} {l : ℤ} (hn : p.F=n)
    (he : p.C+l^2=2*n) (hs : l^2 ≤ p.a^2) : Good n := by
  unfold F at hn
  unfold C at he
  have hd : 2 ∣ p.a-l := by
    have h := congrArg (fun v : ℤ => (v : ZMod 2)) he
    push_cast at h
    have ha : ∀ x y z w n : ZMod 2, x^2+4*y^2+4*z^2+w^2=2*n → x=w := by decide
    have hh := (ZMod.intCast_eq_intCast_iff p.a l 2).mp (ha _ _ _ _ _ h)
    norm_num [Int.modEq_iff_dvd] at hh
    omega
  obtain ⟨y,hy⟩ := hd
  obtain ⟨x,hx⟩ : ∃ x : ℤ, p.a+l=2*x := ⟨y+l,by omega⟩
  have h₁ : p.a=x+y := by omega
  have h₂ : l=x-y := by omega
  rw [h₁,h₂] at he hs
  rw [h₁] at hn
  refine ofInt x y (p.s+p.d) (p.s-p.d) p.t (by nlinarith) ?_ ?_
  · apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination -he
  · apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination 2*hn - he

lemma fScale (p : Frame) (e : ℤ) : (p.scale e).F=e^2*p.F := by
  simp only [F,scale]; ring

lemma cScale (p : Frame) (e : ℤ) : (p.scale e).C=e^2*p.C := by
  simp only [C,scale]; ring


inductive Move where
  | exchange | negate | plus | minus | up | down

def step (p : Frame) : Move → Frame
  | .exchange => ⟨p.a,p.s,p.t,p.d⟩
  | .negate => ⟨p.a,p.s,-p.d,p.t⟩
  | .plus => ⟨p.a,2*p.s+p.d,3*p.s+2*p.d,p.t⟩
  | .minus => ⟨p.a,2*p.s-p.d,2*p.d-3*p.s,p.t⟩
  | .up => ⟨3*p.a+4*p.d,p.s,2*p.a+3*p.d,p.t⟩
  | .down => ⟨3*p.a-4*p.d,p.s,3*p.d-2*p.a,p.t⟩

def act (p : Frame) : List Move → Frame
  | [] => p
  | j::w => (p.step j).act w

lemma stepF (p : Frame) (j : Move) : (p.step j).F=p.F := by
  cases j <;> simp only [step,F] <;> ring

lemma stepLine (p u : Frame) (k : ℤ) (j : Move) :
    (p.line u k).step j = (p.step j).line (u.step j) k := by
  cases j <;> simp only [step,line] <;> congr 1 <;> ring

lemma actF (p : Frame) (w : List Move) : (p.act w).F=p.F := by
  induction w generalizing p with
  | nil => rfl
  | cons j w ih => rw [act,ih,stepF]

lemma actLine (p u : Frame) (k : ℤ) (w : List Move) :
    (p.line u k).act w = (p.act w).line (u.act w) k := by
  induction w generalizing p u with
  | nil => rfl
  | cons j w ih => rw [act,stepLine,ih,act,act]

def axis (e g h : ℤ) : Frame := ⟨2*e,0,g,h⟩
def origin (e g h s r : ℤ) : Frame := ⟨0,2*e*s,h*r,-g*r⟩

lemma seed {e g h s r n : ℤ} (hn : n=6*s^2-r^2) (hg : g^2+h^2=2*e^2) (k : ℤ) :
    ((axis e g h).line (origin e g h s r) k).F=(2*e)^2*n := by
  simp only [F,line,axis,origin]
  rw [hn]
  linear_combination -2*(k^2+r^2)*hg


lemma costIdentity (p u : Frame) (k : ℤ) :
    p.C*(p.line u k).C=(p.C*k+p.B u)^2+p.C*u.C-(p.B u)^2 := by
  simp only [line,B,C]
  ring

def Test (n : ℕ) (p u : Frame) (e : ℤ) :=
  0 < p.C ∧ ∃ m l : ℤ,
    m^2+p.C*e^2*l^2=p.C*(2*(n:ℤ)*e^2-u.C)+(p.B u)^2 ∧
    p.C ∣ m-p.B u ∧
    ∃ v : Frame, p.line u ((m-p.B u)/p.C) = v.scale e ∧ l^2 ≤ v.a^2

lemma ofTest {n : ℕ} {p u : Frame} {e : ℤ} (he : e ≠ 0)
    (hf : ∀ k : ℤ, (p.line u k).F=e^2*(n:ℤ)) (ht : Test n p u e) : Good n := by
  obtain ⟨hp,m,l,hq,hd,v,hv,hs⟩ := ht
  let k := (m-p.B u)/p.C
  have hk : p.C*k+p.B u=m := by
    unfold k
    rw [Int.mul_ediv_cancel' hd]
    ring
  have hnorm := hf k
  have hc := costIdentity p u k
  change p.line u k = v.scale e at hv
  rw [hv,fScale] at hnorm
  rw [hk,hv,cScale] at hc
  refine ofFrame (mul_left_cancel₀ (pow_ne_zero 2 he) hnorm) ?_ hs
  apply mul_left_cancel₀ (mul_ne_zero hp.ne' (pow_ne_zero 2 he))
  linear_combination hc + hq

lemma byRotation {n : ℕ} {e g h s r : ℤ} (hn : (n:ℤ)=6*s^2-r^2)
    (he : e ≠ 0) (hg : g^2+h^2=2*e^2) (w : List Move)
    (ht : Test n ((axis e g h).act w) ((origin e g h s r).act w) (2*e)) : Good n := by
  refine ofTest (mul_ne_zero (by decide) he) ?_ ht
  intro k
  rw [← actLine,actF]
  exact seed hn hg k

lemma parameter {p : Frame} {n r : ℤ} (hn : n=6*p.s^2-r^2) (hf : p.F=n) :
    ∃ g h : ℤ, let e := p.a^2+r^2;
                g^2+h^2=2*e^2 ∧ (axis e g h).line (origin e g h p.s r) p.a =
                  p.scale (2*e) := by
  unfold F at hf
  refine ⟨2*(p.a*p.d-r*p.t),2*(r*p.d+p.a*p.t),?_,?_⟩
  · linear_combination -2*(p.a^2+r^2)*(hf + hn)
  · simp only [line,origin,axis,scale]
    congr 1 <;> ring

end Frame



namespace Frame

def posF (p : Frame) := p.a^2-2*p.s^2+6*p.d^2+2*p.t^2

lemma ofPositiveFrame {n : ℕ} {p : Frame} {l : ℤ} (hn : p.posF=n)
    (he : p.C+l^2=2*n) (hs : p.a^2 ≤ l^2) : Good n := by
  unfold posF at hn
  unfold C at he
  have hd : 2 ∣ p.a-l := by
    have h := congrArg (fun v : ℤ => (v : ZMod 2)) he
    push_cast at h
    have ha : ∀ x y z w n : ZMod 2, x^2+4*y^2+4*z^2+w^2=2*n → x=w := by decide
    have hh := (ZMod.intCast_eq_intCast_iff p.a l 2).mp (ha _ _ _ _ _ h)
    norm_num [Int.modEq_iff_dvd] at hh
    omega
  obtain ⟨y,hy⟩ := hd
  obtain ⟨x,hx⟩ : ∃ x : ℤ, p.a+l=2*x := ⟨y+l,by omega⟩
  have h₁ : p.a=x+y := by omega
  have h₂ : l=x-y := by omega
  rw [h₁,h₂] at he hs
  rw [h₁] at hn
  refine ofInt x (-y) (p.s+p.d) (p.s-p.d) p.t (by nlinarith) ?_ ?_
  · apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination -he
  · apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination he - 2*hn


lemma posScale (p : Frame) (e : ℤ) : (p.scale e).posF=e^2*p.posF := by
  simp only [posF,scale]; ring

inductive Change where
  | negS | negT | plus | minus | shear (j : ℤ) | drift (j : ℤ)

def change (p : Frame) : Change → Frame
  | .negS => ⟨p.a,-p.s,p.d,p.t⟩
  | .negT => ⟨p.a,p.s,p.d,-p.t⟩
  | .plus => ⟨p.a,2*p.s+3*p.d,p.s+2*p.d,p.t⟩
  | .minus => ⟨p.a,2*p.s-3*p.d,2*p.d-p.s,p.t⟩
  | .shear j => ⟨p.a+2*j*(p.s+p.t),p.s+j*p.a+j^2*(p.s+p.t),
      p.d,p.t-j*p.a-j^2*(p.s+p.t)⟩

  | .drift j => ⟨p.a,p.s+6*j*p.d+6*j^2*(p.s+p.t),
      p.d+2*j*(p.s+p.t),p.t-6*j*p.d-6*j^2*(p.s+p.t)⟩

def walk (p : Frame) : List Change → Frame
  | [] => p
  | j::w => (p.change j).walk w

lemma changeF (p : Frame) (j : Change) : (p.change j).posF=p.posF := by
  cases j <;> simp only [change,posF] <;> ring

lemma changeLine (p u : Frame) (k : ℤ) (j : Change) :
    (p.line u k).change j = (p.change j).line (u.change j) k := by
  cases j <;> simp only [change,line] <;> congr 1 <;> ring

lemma walkF (p : Frame) (w : List Change) : (p.walk w).posF=p.posF := by
  induction w generalizing p with
  | nil => rfl
  | cons j w ih => rw [walk,ih,changeF]

lemma walkLine (p u : Frame) (k : ℤ) (w : List Change) :
    (p.line u k).walk w = (p.walk w).line (u.walk w) k := by
  induction w generalizing p u with
  | nil => rfl
  | cons j w ih => rw [walk,changeLine,ih,walk,walk]


def direction (e g h : ℤ) : Frame := ⟨-2*h,e,0,g⟩
def anchor (e g h u v : ℤ) : Frame := ⟨g*u,0,e*v,h*u⟩

lemma start {e g h u v n : ℤ} (hn : n=u^2+6*v^2) (hg : g^2+2*h^2=e^2) (k : ℤ) :
    ((direction e g h).line (anchor e g h u v) k).posF=e^2*n := by
  simp only [posF,line,direction,anchor]
  rw [hn]
  linear_combination (u^2+2*k^2)*hg

def PlusTest (n : ℕ) (p u : Frame) (e : ℤ) :=
  0 < p.C ∧ ∃ m l : ℤ,
    m^2+p.C*e^2*l^2=p.C*(2*(n:ℤ)*e^2-u.C)+(p.B u)^2 ∧
    p.C ∣ m-p.B u ∧
    ∃ v : Frame, p.line u ((m-p.B u)/p.C) = v.scale e ∧ v.a^2 ≤ l^2

lemma ofPlusTest {n : ℕ} {p u : Frame} {e : ℤ} (he : e ≠ 0)
    (hf : ∀ k : ℤ, (p.line u k).posF=e^2*(n:ℤ)) (ht : PlusTest n p u e) : Good n := by
  obtain ⟨hp,m,l,hq,hd,v,hv,hs⟩ := ht
  let k := (m-p.B u)/p.C
  have hk : p.C*k+p.B u=m := by
    unfold k
    rw [Int.mul_ediv_cancel' hd]
    ring
  have hnorm := hf k
  have hc := costIdentity p u k
  change p.line u k = v.scale e at hv
  rw [hv,posScale] at hnorm
  rw [hk,hv,cScale] at hc
  refine ofPositiveFrame (mul_left_cancel₀ (pow_ne_zero 2 he) hnorm) ?_ hs
  apply mul_left_cancel₀ (mul_ne_zero hp.ne' (pow_ne_zero 2 he))
  linear_combination hc + hq


lemma byPositiveRotation {n : ℕ} {e g h u v : ℤ} (hn : (n:ℤ)=u^2+6*v^2)
    (he : e ≠ 0) (hg : g^2+2*h^2=e^2) (w : List Change)
    (ht : PlusTest n ((direction e g h).walk w) ((anchor e g h u v).walk w) e) : Good n := by
  refine ofPlusTest he ?_ ht
  intro k
  rw [← walkLine,walkF]
  exact start hn hg k

lemma plusParameter {p : Frame} {n u : ℤ} (hn : n=u^2+6*p.d^2) (hf : p.posF=n) :
    ∃ g h : ℤ, let e := u^2+2*p.s^2;
                g^2+2*h^2=e^2 ∧ (direction e g h).line (anchor e g h u p.d) p.s =
                  p.scale e := by
  unfold posF at hf
  refine ⟨p.a*u+2*p.t*p.s,p.t*u-p.a*p.s,?_,?_⟩
  · linear_combination (u^2+2*p.s^2)*(hf + hn)
  · simp only [line,direction,anchor,scale]
    congr 1 <;> ring

end Frame

namespace Frame

def ParabolicTest (n : ℕ) : Prop :=
  ∃ a d u v l : ℤ, a^2+6*d^2-(n:ℤ)=2*u*v ∧ 2 ∣ u+v ∧
    l^2=(n:ℤ)+2*d^2-u^2-4*u*v-v^2 ∧ a^2 ≤ l^2

lemma ofParabolicTest {n : ℕ} (h : ParabolicTest n) : Good n := by
  obtain ⟨a,d,u,v,l,h₁,⟨s,hs⟩,h₂,h₃⟩ := h
  have hv : v=2*s-u := by omega
  rw [hv] at h₁ h₂
  refine ofPositiveFrame (p := ⟨a,s,d,u-s⟩) (l:=l) ?_ ?_ h₃
  · simp only [posF]
    linear_combination h₁
  · simp only [C]
    linear_combination h₁ + h₂

lemma shearIdentity {a u v d n : ℤ} (h : a^2+6*d^2-n=2*u*v) (j : ℤ) :
    (a+2*j*u)^2+6*d^2-n=2*u*(v+2*j*a+2*j^2*u) := by
  linear_combination h

lemma viaShear {n : ℕ} {a u v d : ℤ} (h : a^2+6*d^2-n=2*u*v)
    (hp : 2 ∣ u+v) (j l : ℤ)
    (he : let w := v+2*j*a+2*j^2*u; l^2=(n:ℤ)+2*d^2-u^2-4*u*w-w^2)
    (hs : (a+2*j*u)^2 ≤ l^2) : Good n := by
  obtain ⟨s,hs'⟩ := hp
  exact ofParabolicTest ⟨a+2*j*u,d,u,v+2*j*a+2*j^2*u,l,shearIdentity h j,
    ⟨s+j*a+j^2*u,by linear_combination hs'⟩,he,hs⟩

end Frame


namespace Frame

def NegativeTest (n : ℕ) : Prop :=
  ∃ r s e g h : ℤ, ∃ w : List Move, (n:ℤ) = 6*s^2-r^2 ∧ e ≠ 0 ∧
    g^2+h^2=2*e^2 ∧ Test n ((axis e g h).act w) ((origin e g h s r).act w) (2*e)

def PositiveTest (n : ℕ) : Prop :=
  ∃ u v e g h : ℤ, ∃ w : List Change, (n:ℤ) = u^2+6*v^2 ∧ e ≠ 0 ∧
    g^2+2*h^2=e^2 ∧ PlusTest n ((direction e g h).walk w) ((anchor e g h u v).walk w) e

lemma ofNegativeTest {n : ℕ} (ht : NegativeTest n) : Good n := by
  obtain ⟨r,s,e,g,h,w,hn,he,hg,hc⟩ := ht
  exact byRotation hn he hg w hc

lemma ofPositiveTest {n : ℕ} (ht : PositiveTest n) : Good n := by
  obtain ⟨u,v,e,g,h,w,hn,he,hg,hc⟩ := ht
  exact byPositiveRotation hn he hg w hc

end Frame


end FourSquareRefinement
