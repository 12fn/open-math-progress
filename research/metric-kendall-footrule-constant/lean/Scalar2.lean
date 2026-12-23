import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/- The six-variable inequality behind the bound 13/5, with p=7/16 and lambda=9/16.
   `go` checks a subdivision of a box with natural numbers in units 1/O.
   `goSound` proves that a successful check implies the real inequality. -/
namespace Scalar

abbrev O : Nat := 1048576
abbrev top : Nat := 5452595
@[reducible] def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (f 0) (fun n _ => f (n+1)) x
lemma forceEq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl

lemma forceEx {x : Nat} {f : Nat → Bool} (h : force x f = true) : ∃ v, x = v ∧ f v = true :=
  ⟨x,rfl,forceEq x f ▸ h⟩

abbrev up (a b : Nat) : Nat := a/b+1
def peak (a q : Nat) : Nat :=
  cond (Nat.ble (7*q+7*a) (16*O)) (up (a*(16*O-7*q)) (16*O))
    (force (16*O+7*a-7*q) fun s => up (s*s) (448*O))

def fine (b0 b1 a0 a1' y0' y1' z0 z1' q0 q1 r0 r1 : Nat) : Bool :=
  force (min y1' (min O (up (O*O) (O+q0)))) fun y1 =>
  or (Nat.ble (y1+1) z0) <| or (Nat.ble ((O-y0')*O+1) (q0*y0')) <|
  force (min z1' y1) fun z1 =>
  force (max y0' (max z0 (a0*O/(a0+q1)))) fun y0 =>
  or (Nat.ble (y1+1) y0) <|
  force (min a1' (up (O*O) (max O (O+r0-up ((O-b0)*y1) O)))) fun a1 =>
  or (Nat.ble (a1+1) a0) <|
  force (max b0 ((a0*y1*q1+a0*(O-y1)*O-y1*q1*O)*O/(a0*y1*q1))) fun s =>
  force ((O*O+b0*b0/O*(y1-z1)+(O-y1)*(s*s/O))/(2*O)) fun g =>
  force (O-up a1 2) fun h =>
  force (16*O-9*(b0*z0/O)) fun nl =>
  force (16*O-9*a0) fun nu =>
  force (max a0 (q1*y0/(O-y0))) fun t =>
  force (max z0 (r1*a0*O/(O*O-b0*a0))) fun u =>
  force (up (b1*z1) O) fun be =>
  Nat.ble (O + up ((16*O+7*a1-7*q0)*(O+up (nl*q1) (7*O+9*(g*t/O)))) (16*O)
    + up (up (nl*O) (7*O+9*(g*a0/O))*peak a1 q0) O
    + up ((16*O+7*be-7*r0)*(O+up (nu*r1) (7*O+9*(h*u/O)))) (16*O)
    + up (up (nu*O) (7*O+9*(h*z0/O))*peak be r0) O) top

/-- Preorder code in base 8, least digit first: 0 to 5 split a coordinate, 6 is a leaf.
Returns the unused code, or 0 on failure. -/
def go : Nat → Nat → (b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 : Nat) → Nat
  | 0, _, _,_,_,_,_,_,_,_,_,_,_,_ => 0
  | f+1, c, b0,b1,a0,a1,y0,y1,z0,z1,q0,q1,r0,r1 =>
    force (c/8) fun c' =>
    match c%8 with
    | 0 => force ((b0+b1)/2) fun m =>
        force (go f c' b0 m a0 a1 y0 y1 z0 z1 q0 q1 r0 r1) fun d =>
        cond (Nat.beq d 0) 0 (go f d m b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1)
    | 1 => force ((a0+a1)/2) fun m =>
        force (go f c' b0 b1 a0 m y0 y1 z0 z1 q0 q1 r0 r1) fun d =>
        cond (Nat.beq d 0) 0 (go f d b0 b1 m a1 y0 y1 z0 z1 q0 q1 r0 r1)
    | 2 => force ((y0+y1)/2) fun m =>
        force (go f c' b0 b1 a0 a1 y0 m z0 z1 q0 q1 r0 r1) fun d =>
        cond (Nat.beq d 0) 0 (go f d b0 b1 a0 a1 m y1 z0 z1 q0 q1 r0 r1)
    | 3 => force ((z0+z1)/2) fun m =>
        force (go f c' b0 b1 a0 a1 y0 y1 z0 m q0 q1 r0 r1) fun d =>
        cond (Nat.beq d 0) 0 (go f d b0 b1 a0 a1 y0 y1 m z1 q0 q1 r0 r1)
    | 4 => force ((q0+q1)/2) fun m =>
        force (go f c' b0 b1 a0 a1 y0 y1 z0 z1 q0 m r0 r1) fun d =>
        cond (Nat.beq d 0) 0 (go f d b0 b1 a0 a1 y0 y1 z0 z1 m q1 r0 r1)
    | 5 => force ((r0+r1)/2) fun m =>
        force (go f c' b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 m) fun d =>
        cond (Nat.beq d 0) 0 (go f d b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 m r1)
    | _ => cond (fine b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1) c' 0

/-- Real data of one crossing pair, in units where the larger outer count is 1. -/
structure Data where
  (b a y z q r s t u Q1 Q2 k1 k2 F1 F2 w1 w2 : ℝ)
  b0 : 0 ≤ b
  b1 : b ≤ 1
  a0 : 0 ≤ a
  a1 : a ≤ 1
  z0 : 0 ≤ z
  zy : z ≤ y
  y1 : y ≤ 1
  q0 : 0 ≤ q
  qy : q*y ≤ 1-y
  r0 : 0 ≤ r
  ra : a*(1+r-(1-b)*y) ≤ 1
  sb : b ≤ s
  s1 : s ≤ 1
  sq : (1-y)*a ≤ q*y*(1-a+a*s)
  ta : a ≤ t
  qt : q*y ≤ t*(1-y)
  uz : z ≤ u
  ru : r*a ≤ u*(1-b*a)
  Q10 : 0 ≤ Q1
  Q1h : Q1*(7+9*((1+b^2*(y-z)+(1-y)*s^2)/2)*t) ≤ (16-9*(b*z))*q
  Q20 : 0 ≤ Q2
  Q2h : Q2*(7+9*(1-a/2)*u) ≤ (16-9*a)*r
  k10 : 0 ≤ k1
  k1h : k1*(7+9*((1+b^2*(y-z)+(1-y)*s^2)/2)*a) ≤ 16-9*(b*z)
  k20 : 0 ≤ k2
  k2h : k2*(7+9*(1-a/2)*z) ≤ 16-9*a
  F10 : 0 ≤ F1
  w10 : 0 ≤ w1
  w1a : w1 ≤ a
  F1h : F1 ≤ w1*(1+7/16*a-7/16*q-7/16*w1)
  F20 : 0 ≤ F2
  w20 : 0 ≤ w2
  w2b : w2 ≤ b*z
  F2h : F2 ≤ w2*(1+7/16*(b*z)-7/16*r-7/16*w2)

noncomputable def Data.val (d : Data) : ℝ :=
  1 + max (1+7/16*d.a-7/16*d.q) 0*(1+d.Q1) + d.k1*d.F1
    + max (1+7/16*(d.b*d.z)-7/16*d.r) 0*(1+d.Q2) + d.k2*d.F2

lemma upGe (a b : Nat) (hb : 0 < b) : (a:ℝ)/b ≤ (up a b : Nat) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h := (Nat.lt_mul_div_succ a hb).le
  have h' : (a:ℝ) ≤ (b*(a/b+1) : Nat) := by exact_mod_cast h
  rw [Nat.cast_mul] at h'
  unfold up
  linarith only [h']

lemma upLe {a b : Nat} {x : ℝ} (hb : 0 < b) (h : x*b ≤ a) : x ≤ (up a b : Nat) :=
  le_trans ((le_div_iff₀ (by exact_mod_cast hb)).2 h) (upGe a b hb)

lemma dnLe {a b : Nat} {x : ℝ} (hx : 0 ≤ x) (h : (a:ℝ) ≤ x*b) : ((a/b : Nat):ℝ) ≤ x := by
  rcases Nat.eq_zero_or_pos b with h0|h0
  · simpa [h0] using hx
  · exact Nat.cast_div_le.trans ((div_le_iff₀ (by exact_mod_cast h0)).2 h)

lemma subGe (a b : Nat) : (a:ℝ)-b ≤ (a-b : Nat) := by
  have h : a ≤ (a-b)+b := by omega
  have h' : (a:ℝ) ≤ ((a-b)+b : Nat) := by exact_mod_cast h
  rw [Nat.cast_add] at h'
  linarith only [h']

lemma subLe {a b : Nat} {x : ℝ} (hx : 0 ≤ x) (h : (a:ℝ)-b ≤ x) : ((a-b : Nat):ℝ) ≤ x := by
  rcases le_total b a with h0|h0
  · rwa [Nat.cast_sub h0]
  · rwa [Nat.sub_eq_zero_of_le h0, Nat.cast_zero]

/-- The increasing function q/(A+B k q) evaluated at a larger q. -/
lemma satur {A B k q qb Q N s t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (q0 : 0 ≤ q) (hq : q ≤ qb)
    (hN : 0 ≤ N) (hA' : 0 < A) (hk : k*q ≤ t) (hs : s ≤ k*qb) (hQ : 0 ≤ Q) (h : Q*(A+B*t) ≤ N*q) :
    Q*(A+B*s) ≤ N*qb := by
  rcases q0.eq_or_lt with he|hp
  · have hT : 0 ≤ Q*(B*(t-k*q)) := mul_nonneg hQ (mul_nonneg hB (sub_nonneg.2 hk))
    rw [← he] at h hT
    have hz : Q = 0 := by
      apply le_antisymm _ hQ
      by_contra hc
      have := mul_pos (lt_of_not_ge hc) hA'
      linarith only [this,h,hT]
    rw [hz,zero_mul]
    exact mul_nonneg hN (q0.trans hq)
  · apply le_of_mul_le_mul_right _ hp
    have h1 := mul_nonneg (mul_nonneg hQ hA) (sub_nonneg.2 hq)
    have h2 := mul_nonneg (mul_nonneg hQ hB) (mul_nonneg q0 (sub_nonneg.2 hs))
    have h3 := mul_nonneg (mul_nonneg hQ hB) (mul_nonneg (q0.trans hq) (sub_nonneg.2 hk))
    have h4 := mul_le_mul_of_nonneg_right h (q0.trans hq)
    linarith only [h1,h2,h3,h4]

lemma peakGe {a q w F : ℝ} {a1 q0 : Nat} (h0 : 0 ≤ w) (hw : w ≤ a)
    (ha : a*1048576 ≤ a1) (hq : (q0:ℝ) ≤ q*1048576) (hF : F ≤ w*(1+7/16*a-7/16*q-7/16*w)) :
    F*1048576 ≤ (peak a1 q0 : Nat) := by
  obtain ⟨A,eA⟩ : ∃ A : ℝ, (a1:ℝ) = A*1048576 := ⟨a1/1048576, by ring⟩
  obtain ⟨B,eB⟩ : ∃ B : ℝ, (q0:ℝ) = B*1048576 := ⟨q0/1048576, by ring⟩
  have hA : a ≤ A := by linarith only [ha,eA]
  have hB : B ≤ q := by linarith only [hq,eB]
  have hF' : F ≤ w*(1+7/16*A-7/16*B-7/16*w) :=
    hF.trans (mul_le_mul_of_nonneg_left (by linarith only [hA,hB]) h0)
  unfold peak
  rcases hc : Nat.ble (7*q0+7*a1) (16*O) with _|_
  · simp only [cond_false,forceEq]
    have hs := subGe (16*O+7*a1) (7*q0)
    push_cast at hs
    generalize hS : 16*O+7*a1-7*q0 = S at hs ⊢
    have s0 : (0:ℝ) ≤ S := Nat.cast_nonneg _
    have h1 : 16*(1+7/16*A-7/16*B)*1048576 ≤ (S:ℝ) := by rw [eA,eB] at hs; linarith only [hs]
    have h2 : F*16777216 ≤ w*(S-7*w*1048576) := by
      have h3 := mul_le_mul_of_nonneg_left h1 h0
      linarith only [mul_le_mul_of_nonneg_right hF' (show (0:ℝ) ≤ 16777216 by norm_num),h3]
    have h4 : (w*(S-7*w*1048576))*29360128 ≤ (S:ℝ)*S := by
      linarith only [sq_nonneg ((S:ℝ)-14*(w*1048576))]
    apply upLe (by norm_num)
    push_cast
    linarith only [h4,h2]
  · simp only [cond_true]
    have hc' : 7*q0+7*a1 ≤ 16*O := Nat.le_of_ble_eq_true hc
    have hr : 7*(q0:ℝ)+7*a1 ≤ 16*1048576 := by exact_mod_cast hc'
    have hs := subGe (16*O) (7*q0)
    push_cast at hs
    have h1 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) a1)
    have h2 : 7*A+7*B ≤ 16 := by rw [eA,eB] at hr; linarith only [hr]
    have h3 := mul_nonneg (sub_nonneg.2 (hw.trans hA))
      (show 0 ≤ 1-7/16*B-7/16*w by linarith only [h2,hw,hA])
    have h4 : F ≤ A*(1-7/16*B) := by linarith only [h3,hF']
    apply upLe (by norm_num)
    rw [Nat.cast_mul]
    rw [eB] at h1
    nth_rewrite 1 [eA] at h1
    push_cast at h1 ⊢
    linarith only [h1,h4]

lemma yLow {a y q s : ℝ} {a0 q1 : Nat} (ha : 0 ≤ a) (y0 : 0 ≤ y) (y1 : y ≤ 1) (q0 : 0 ≤ q) (s1 : s ≤ 1)
    (h : (1-y)*a ≤ q*y*(1-a+a*s)) (A0 : (a0:ℝ) ≤ a*1048576) (Q1 : q*1048576 ≤ q1) :
    ((a0*O/(a0+q1) : Nat):ℝ) ≤ y*1048576 := by
  apply dnLe (by positivity)
  have h1 : (1-y)*a ≤ q*y := h.trans (mul_le_of_le_one_right (mul_nonneg q0 y0)
    (by linarith only [mul_le_mul_of_nonneg_left s1 ha]))
  push_cast
  linarith only [mul_le_mul_of_nonneg_left A0 (sub_nonneg.2 y1),mul_le_mul_of_nonneg_left Q1 y0,h1]

lemma sLow {a y q s : ℝ} {a0 y1 q1 : Nat} (ha : 0 ≤ a) (ha1 : a ≤ 1) (y0 : 0 ≤ y) (q0 : 0 ≤ q)
    (s0 : 0 ≤ s) (h : (1-y)*a ≤ q*y*(1-a+a*s)) (A0 : (a0:ℝ) ≤ a*1048576) (Q1 : q*1048576 ≤ q1)
    (Y1 : y*1048576 ≤ y1) (hy : y1 ≤ O) :
    (((a0*y1*q1+a0*(O-y1)*O-y1*q1*O)*O/(a0*y1*q1) : Nat):ℝ) ≤ s*1048576 := by
  obtain ⟨A,eA⟩ : ∃ A : ℝ, (a0:ℝ) = A*1048576 := ⟨a0/1048576, by ring⟩
  obtain ⟨Y,eY⟩ : ∃ Y : ℝ, (y1:ℝ) = Y*1048576 := ⟨y1/1048576, by ring⟩
  obtain ⟨B,eB⟩ : ∃ B : ℝ, (q1:ℝ) = B*1048576 := ⟨q1/1048576, by ring⟩
  have cn (n : Nat) : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hA : A ≤ a := by linarith only [A0,eA]
  have hA0 : 0 ≤ A := by linarith only [cn a0,eA]
  have hY : y ≤ Y := by linarith only [Y1,eY]
  have hB : q ≤ B := by linarith only [Q1,eB]
  have hm : 0 ≤ 1-A+A*s := by linarith only [mul_nonneg hA0 s0,hA,ha1]
  have key : A*(1-Y) ≤ B*Y*(1-A+A*s) := by
    have h1 : A*(1-y) ≤ q*y*(1-A+A*s) := by
      rcases ha.eq_or_lt with h0|h0
      · have : A = 0 := le_antisymm (by linarith only [hA,h0]) hA0
        rw [this,zero_mul]; norm_num; exact mul_nonneg q0 y0
      · apply le_of_mul_le_mul_left _ h0
        linarith only [mul_le_mul_of_nonneg_left h hA0,
          mul_nonneg (mul_nonneg q0 y0) (sub_nonneg.2 hA)]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hB hY y0 (q0.trans hB)) hm
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hY hA0]
  have h3 : ((a0*y1*q1+a0*(O-y1)*O-y1*q1*O : Nat):ℝ) ≤ s*(a0*y1*q1) := by
    apply subLe (by have := cn a0; have := cn y1; have := cn q1; positivity)
    rw [Nat.cast_add,Nat.cast_mul (a0*(O-y1)),Nat.cast_mul a0 (O-y1),Nat.cast_sub hy]
    push_cast
    rw [eA,eY,eB]
    linarith only [key]
  apply dnLe (by positivity)
  rw [Nat.cast_mul (_-_)]
  push_cast at h3 ⊢
  linarith only [h3]

lemma gLow {b y z s : ℝ} {b0 y1 z1 s0 : Nat} (zy : z ≤ y) (hy1 : y ≤ 1)
    (B0 : (b0:ℝ) ≤ b*1048576) (S0 : (s0:ℝ) ≤ s*1048576) (hbs : b0 ≤ s0)
    (Y1 : y*1048576 ≤ y1) (Z1 : z*1048576 ≤ z1) (hy : y1 ≤ O) (hz : z1 ≤ y1) :
    (((O*O+b0*b0/O*(y1-z1)+(O-y1)*(s0*s0/O))/(2*O) : Nat):ℝ) ≤ (1+b^2*(y-z)+(1-y)*s^2)/2*1048576 := by
  have cn (n : Nat) : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have sq {x : ℝ} {n : Nat} (h : (n:ℝ) ≤ x*1048576) : ((n*n/O : Nat):ℝ) ≤ x^2*1048576 := by
    apply dnLe (by positivity)
    push_cast
    linarith only [mul_le_mul h h (cn _) ((cn _).trans h)]
  have h1 := sq B0
  have h2 := sq S0
  have h3 : ((b0*b0/O : Nat):ℝ) ≤ (s0*s0/O : Nat) := by
    exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul hbs hbs)
  have h4 := mul_nonneg (sq_nonneg b) (sub_nonneg.2 zy)
  have h5 := mul_nonneg (sub_nonneg.2 hy1) (sq_nonneg s)
  apply dnLe (by positivity)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul (b0*b0/O),Nat.cast_mul (O-y1),Nat.cast_sub hy,
    Nat.cast_sub hz]
  have h6 := cn (b0*b0/O)
  generalize ((b0*b0/O : Nat):ℝ) = B at *
  generalize ((s0*s0/O : Nat):ℝ) = C at *
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 zy),
    mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hy1),
    mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 Y1),mul_nonneg h6 (sub_nonneg.2 Z1)]

/-- All data in the box satisfy the bound. -/
def Cov (b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 : Nat) : Prop :=
  ∀ d : Data, (b0:ℝ) ≤ d.b*1048576 → d.b*1048576 ≤ b1 → (a0:ℝ) ≤ d.a*1048576 → d.a*1048576 ≤ a1 →
    (y0:ℝ) ≤ d.y*1048576 → d.y*1048576 ≤ y1 → (z0:ℝ) ≤ d.z*1048576 → d.z*1048576 ≤ z1 →
    (q0:ℝ) ≤ d.q*1048576 → d.q*1048576 ≤ q1 → (r0:ℝ) ≤ d.r*1048576 → d.r*1048576 ≤ r1 →
    d.val*1048576 ≤ top

lemma sideSound {al q Q k F w N G t x κ : ℝ} {a1 q0 q1 n g tt x0 : Nat}
    (w0 : 0 ≤ w) (hw : w ≤ al) (F0 : 0 ≤ F) (hF : F ≤ w*(1+7/16*al-7/16*q-7/16*w))
    (ha : al*1048576 ≤ a1) (hq0 : (q0:ℝ) ≤ q*1048576) (hq1 : q*1048576 ≤ q1) (hq : 0 ≤ q)
    (hG : 0 ≤ G) (hN : 0 ≤ N) (hQ : 0 ≤ Q) (hQ' : Q*(7+9*G*t) ≤ N*q) (hκ : κ*q ≤ t)
    (htt : (tt:ℝ) ≤ κ*q1 ∨ (tt:ℝ) ≤ t*1048576) (hk : 0 ≤ k) (hk' : k*(7+9*G*x) ≤ N) (hx : (x0:ℝ) ≤ x*1048576)
    (hg : (g:ℝ) ≤ G*1048576) (hn : N*1048576 ≤ n) :
    (max (1+7/16*al-7/16*q) 0*(1+Q)+k*F)*1048576 ≤
      (up ((16*O+7*a1-7*q0)*(O+up (n*q1) (7*O+9*(g*tt/O)))) (16*O) : Nat)
      + (up (up (n*O) (7*O+9*(g*x0/O))*peak a1 q0) O : Nat) := by
  have cn (n : Nat) : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : Q*(7+9*G*((tt:ℝ)/1048576)) ≤ N*((q1:ℝ)/1048576) := by
    rcases htt with htt|htt
    · exact satur (by norm_num) (show 0 ≤ 9*G by positivity)
        hq (by linarith only [hq1]) hN (by norm_num) hκ (by linarith only [htt]) hQ hQ'
    · have e1 := mul_le_mul_of_nonneg_left (show (tt:ℝ)/1048576 ≤ t by linarith only [htt])
        (mul_nonneg hQ (show 0 ≤ 9*G by positivity))
      have e2 := mul_le_mul_of_nonneg_left (show q ≤ (q1:ℝ)/1048576 by linarith only [hq1]) hN
      linarith only [e1,e2,hQ']
  have h2 : Q*1048576 ≤ (up (n*q1) (7*O+9*(g*tt/O)) : Nat) := by
    apply upLe (by positivity)
    have h3 : ((g*tt/O : Nat):ℝ) ≤ G*tt := by
      apply dnLe (mul_nonneg hG (cn _))
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hg (cn tt)]
    rw [Nat.cast_add,Nat.cast_mul 9,Nat.cast_mul n]
    push_cast  at h3 ⊢
    linarith only [mul_le_mul_of_nonneg_left h3 hQ,h1,mul_le_mul_of_nonneg_right hn (cn q1)]
  have h4 : k*1048576 ≤ (up (n*O) (7*O+9*(g*x0/O)) : Nat) := by
    apply upLe (by positivity)
    have h3 : ((g*x0/O : Nat):ℝ) ≤ G*x*1048576 := by
      have hx' := (cn x0).trans hx
      apply dnLe (by linarith only [mul_nonneg hG hx'])
      push_cast
      linarith only [mul_le_mul hg hx (cn _) (by positivity)]
    rw [Nat.cast_add,Nat.cast_mul 9,Nat.cast_mul n]
    push_cast  at h3 ⊢
    linarith only [mul_le_mul_of_nonneg_left h3 hk,hk',hn]
  have h6 := subGe (16*O+7*a1) (7*q0)
  push_cast at h6
  have h7 := peakGe w0 hw ha hq0 hF
  generalize 16*O+7*a1-7*q0 = C at h6 ⊢
  have h5 : max (1+7/16*al-7/16*q) 0*16777216 ≤ (C:ℝ) := by
    rw [max_mul_of_nonneg _ _ (by norm_num)]
    apply max_le _ (by rw [zero_mul]; exact cn _)
    linarith only [h6,ha,hq0]
  generalize up (n*q1) (7*O+9*(g*tt/O)) = A at h2 ⊢
  generalize up (n*O) (7*O+9*(g*x0/O)) = B at h4 ⊢
  generalize peak a1 q0 = E at h7 ⊢
  generalize max (1+7/16*al-7/16*q) 0 = D at h5 ⊢
  rw [add_mul]
  apply add_le_add
  · apply upLe (by norm_num)
    push_cast
    have h8 := mul_le_mul h5 (show (1+Q)*1048576 ≤ 1048576+(A:ℝ) by linarith only [h2])
      (by positivity) (cn _)
    linarith only [h8]
  · apply upLe (by norm_num)
    push_cast
    linarith only [mul_le_mul h4 h7 (by positivity) (cn _)]

set_option maxRecDepth 20000 in
lemma fineSound {b0 b1 a0 a1' y0' y1' z0 z1' q0 q1 r0 r1 : Nat}
    (hf : fine b0 b1 a0 a1' y0' y1' z0 z1' q0 q1 r0 r1 = true) :
    Cov b0 b1 a0 a1' y0' y1' z0 z1' q0 q1 r0 r1 := by
  intro d B0 B1 A0 A1' Y0' Y1' Z0 Z1' Q0 Q1 R0 R1
  have hb := d.b0
  have hb1 := d.b1
  have ha := d.a0
  have ha1 := d.a1
  have hz := d.z0
  have hy : 0 ≤ d.y := hz.trans d.zy
  have hy1 := d.y1
  have hz1 := d.zy.trans hy1
  have hq := d.q0
  have hr := d.r0
  have hbz : 0 ≤ d.b*d.z := mul_nonneg hb hz
  have hbz1 : d.b*d.z ≤ 1 := mul_le_one₀ hb1 hz hz1
  have hba : d.b*d.a ≤ 1 := mul_le_one₀ hb1 ha ha1
  have cn (n : Nat) : (0:ℝ) ≤ n := Nat.cast_nonneg n
  unfold fine at hf
  obtain ⟨y1,hY1,hf⟩ := forceEx hf
  have Y1 : d.y*1048576 ≤ y1 := by
    rw [← hY1, Nat.cast_min, Nat.cast_min]
    refine le_min Y1' (le_min (by push_cast; linarith only [hy1]) (upLe (by positivity) ?_))
    push_cast
    linarith only [mul_le_mul_of_nonneg_left Q0 hy,d.qy]
  have Y1O : y1 ≤ O := hY1 ▸ (min_le_right _ _).trans (min_le_left _ _)
  rcases Bool.or_eq_true _ _ |>.mp hf with h|hf
  · have h' : (y1:ℝ)+1 ≤ z0 := by exact_mod_cast Nat.le_of_ble_eq_true h
    linarith only [h',Y1,Z0,d.zy]
  rcases Bool.or_eq_true _ _ |>.mp hf with h|hf
  · have h' := Nat.le_of_ble_eq_true h
    have h2 : (((O-y0')*O+1 : Nat):ℝ) ≤ (q0*y0' : Nat) := by exact_mod_cast h'
    have h3 := subGe O y0'
    push_cast at h2 h3
    linarith only [h2,mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ 1048576 by norm_num),d.qy,
      mul_le_mul Q0 Y0' (cn _) (mul_nonneg hq (show (0:ℝ) ≤ 1048576 by norm_num)),Y0']
  obtain ⟨z1,hZ1,hf⟩ := forceEx hf
  have Z1 : d.z*1048576 ≤ z1 := by
    rw [← hZ1, Nat.cast_min]
    exact le_min Z1' (by linarith only [Y1,d.zy])
  have Z1Y : z1 ≤ y1 := hZ1 ▸ min_le_right _ _
  obtain ⟨y0,hY0,hf⟩ := forceEx hf
  have Y0 : (y0:ℝ) ≤ d.y*1048576 := by
    rw [← hY0, Nat.cast_max, Nat.cast_max]
    exact max_le Y0' (max_le (by linarith only [Z0,d.zy]) (yLow ha hy hy1 hq d.s1 d.sq A0 Q1))
  rcases Bool.or_eq_true _ _ |>.mp hf with h|hf
  · have h' : (y1:ℝ)+1 ≤ y0 := by exact_mod_cast Nat.le_of_ble_eq_true h
    linarith only [h',Y1,Y0]
  obtain ⟨a1,hA1,hf⟩ := forceEx hf
  have A1 : d.a*1048576 ≤ a1 := by
    rw [← hA1, Nat.cast_min]
    refine le_min A1' (upLe (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) ?_)
    have h1 := subGe O b0
    have h2 : (1-d.b)*d.y*1048576 ≤ (up ((O-b0)*y1) O : Nat) := by
      apply upLe (by norm_num)
      push_cast at h1 ⊢
      have h3 : (1-d.b)*1048576 ≤ ((O-b0 : Nat):ℝ) := by linarith only [h1,B0]
      linarith only [mul_le_mul h3 Y1 (by positivity) (cn _)]
    generalize up ((O-b0)*y1) O = v at h2 ⊢
    have h4 : ((max O (O+r0-v) : Nat):ℝ)*d.a ≤ 1048576 := by
      rw [Nat.cast_max,max_mul_of_nonneg _ _ ha]
      apply max_le (by push_cast; linarith only [ha1])
      rcases le_total v (O+r0) with h0|h0
      · rw [Nat.cast_sub h0]
        push_cast
        linarith only [mul_le_mul_of_nonneg_right (show (1048576+(r0:ℝ)-v) ≤ (1+d.r-(1-d.b)*d.y)*1048576 by
          linarith only [h2,R0]) ha,d.ra]
      · rw [Nat.sub_eq_zero_of_le h0]
        norm_num
    generalize max O (O+r0-v) = v' at h4 ⊢
    push_cast
    linarith only [h4]
  rcases Bool.or_eq_true _ _ |>.mp hf with h|hf
  · have h' : (a1:ℝ)+1 ≤ a0 := by exact_mod_cast Nat.le_of_ble_eq_true h
    linarith only [h',A1,A0]
  have hs := hb.trans d.sb
  obtain ⟨s0,hs0,hf⟩ := forceEx hf
  have S0 : (s0:ℝ) ≤ d.s*1048576 := by
    rw [← hs0, Nat.cast_max]
    exact max_le (by linarith only [B0,d.sb]) (sLow ha ha1 hy hq hs d.sq A0 Q1 Y1 Y1O)
  have hbs : b0 ≤ s0 := hs0 ▸ le_max_left _ _
  have H0 : 0 ≤ 1-d.a/2 := by linarith only [ha1]
  obtain ⟨g,hg,hf⟩ := forceEx hf
  have Hg := gLow d.zy hy1 B0 S0 hbs Y1 Z1 Y1O Z1Y
  rw [hg] at Hg
  have G0 : 0 ≤ (1+d.b^2*(d.y-d.z)+(1-d.y)*d.s^2)/2 := by
    linarith only [mul_nonneg (sq_nonneg d.b) (sub_nonneg.2 d.zy),
      mul_nonneg (sub_nonneg.2 hy1) (sq_nonneg d.s)]
  obtain ⟨h,hh,hf⟩ := forceEx hf
  have Hh : (h:ℝ) ≤ (1-d.a/2)*1048576 := by
    rw [← hh]
    apply subLe (by linarith only [ha1])
    have := upGe a1 2 (by norm_num)
    push_cast at this ⊢
    linarith only [this,A1]
  obtain ⟨nl,hnl,hf⟩ := forceEx hf
  have Hnl : (16-9*(d.b*d.z))*1048576 ≤ nl := by
    rw [← hnl]
    refine le_trans ?_ (subGe _ _)
    have h1 : ((b0*z0/O : Nat):ℝ) ≤ d.b*d.z*1048576 := by
      apply dnLe (by positivity)
      push_cast
      linarith only [mul_le_mul B0 Z0 (cn _) (by positivity)]
    rw [Nat.cast_mul 9]
    push_cast  at h1 ⊢
    linarith only [h1]
  obtain ⟨nu,hnu,hf⟩ := forceEx hf
  have Hnu : (16-9*d.a)*1048576 ≤ nu := by
    rw [← hnu]
    refine le_trans ?_ (subGe _ _)
    push_cast
    linarith only [A0]
  obtain ⟨tt,ht,hf⟩ := forceEx hf
  obtain ⟨uu,hu,hf⟩ := forceEx hf
  obtain ⟨be,hbe,hf⟩ := forceEx hf
  have Hbe : d.b*d.z*1048576 ≤ be := by
    rw [← hbe]
    apply upLe (by norm_num)
    push_cast
    linarith only [mul_le_mul B1 Z1 (by positivity) (cn _)]
  have K1 : (y0:ℝ)/((O-y0 : Nat):ℝ)*d.q ≤ d.t := by
    rcases Nat.eq_zero_or_pos (O-y0) with h0|h0
    · rw [h0,Nat.cast_zero,div_zero,zero_mul]; exact ha.trans d.ta
    · rw [div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast h0)]
      have h1 := subGe O y0
      push_cast at h1
      linarith only [mul_le_mul_of_nonneg_left (h1) (ha.trans d.ta),mul_le_mul_of_nonneg_left Y0 hq,
        mul_le_mul_of_nonneg_left Y0 (ha.trans d.ta),d.qt]
  have K2 : ((a0*O : Nat):ℝ)/((O*O-b0*a0 : Nat):ℝ)*d.r ≤ d.u := by
    rcases Nat.eq_zero_or_pos (O*O-b0*a0) with h0|h0
    · rw [h0,Nat.cast_zero,div_zero,zero_mul]; exact hz.trans d.uz
    · rw [div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast h0)]
      have h1 := subGe (O*O) (b0*a0)
      have h2 := mul_le_mul B0 A0 (cn _) (by positivity)
      push_cast at h1 ⊢
      linarith only [mul_le_mul_of_nonneg_left h1 (hz.trans d.uz),mul_le_mul_of_nonneg_left h2 (hz.trans d.uz),
        mul_le_mul_of_nonneg_left A0 hr,d.ru]
  have T1 : (tt:ℝ) ≤ (y0:ℝ)/((O-y0 : Nat):ℝ)*q1 ∨ (tt:ℝ) ≤ d.t*1048576 := by
    rw [← ht]
    rcases max_choice a0 (q1*y0/(O-y0)) with h0|h0
    · right; rw [h0]; linarith only [A0,d.ta]
    · left; rw [h0]
      refine Nat.cast_div_le.trans (le_of_eq ?_)
      rw [Nat.cast_mul]; ring
  have T2 : (uu:ℝ) ≤ ((a0*O : Nat):ℝ)/((O*O-b0*a0 : Nat):ℝ)*r1 ∨ (uu:ℝ) ≤ d.u*1048576 := by
    rw [← hu]
    rcases max_choice z0 (r1*a0*O/(O*O-b0*a0)) with h0|h0
    · right; rw [h0]; linarith only [Z0,d.uz]
    · left; rw [h0]
      refine Nat.cast_div_le.trans (le_of_eq ?_)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]; ring
  have S1 := sideSound d.w10 d.w1a d.F10 d.F1h A1 Q0 Q1 hq G0 (by linarith only [hbz1])
    d.Q10 d.Q1h K1 T1 d.k10 d.k1h A0 Hg Hnl
  have S2 := sideSound d.w20 d.w2b d.F20 d.F2h Hbe R0 R1 hr H0 (by linarith only [ha1])
    d.Q20 d.Q2h K2 T2 d.k20 d.k2h Z0 Hh Hnu
  have hf' : ((_ : Nat):ℝ) ≤ (top : Nat) := Nat.cast_le.2 (Nat.le_of_ble_eq_true hf)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add] at hf'
  unfold Data.val
  have ho : ((O:Nat):ℝ) = 1048576 := by norm_num
  rw [ho] at hf'
  linarith only [hf',S1,S2]

section
variable {b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 : Nat} (m : Nat)
lemma cov0 (h : Cov b0 m a0 a1 y0 y1 z0 z1 q0 q1 r0 r1) (h' : Cov m b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1) :
    Cov b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 := fun d x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  (le_total (d.b*1048576) (m:ℝ)).elim (fun e => h d x1 e x3 x4 x5 x6 x7 x8 x9 x10 x11 x12)
    (fun e => h' d e x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12)
lemma cov1 (h : Cov b0 b1 a0 m y0 y1 z0 z1 q0 q1 r0 r1) (h' : Cov b0 b1 m a1 y0 y1 z0 z1 q0 q1 r0 r1) :
    Cov b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 := fun d x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  (le_total (d.a*1048576) (m:ℝ)).elim (fun e => h d x1 x2 x3 e x5 x6 x7 x8 x9 x10 x11 x12)
    (fun e => h' d x1 x2 e x4 x5 x6 x7 x8 x9 x10 x11 x12)
lemma cov2 (h : Cov b0 b1 a0 a1 y0 m z0 z1 q0 q1 r0 r1) (h' : Cov b0 b1 a0 a1 m y1 z0 z1 q0 q1 r0 r1) :
    Cov b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 := fun d x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  (le_total (d.y*1048576) (m:ℝ)).elim (fun e => h d x1 x2 x3 x4 x5 e x7 x8 x9 x10 x11 x12)
    (fun e => h' d x1 x2 x3 x4 e x6 x7 x8 x9 x10 x11 x12)
lemma cov3 (h : Cov b0 b1 a0 a1 y0 y1 z0 m q0 q1 r0 r1) (h' : Cov b0 b1 a0 a1 y0 y1 m z1 q0 q1 r0 r1) :
    Cov b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 := fun d x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  (le_total (d.z*1048576) (m:ℝ)).elim (fun e => h d x1 x2 x3 x4 x5 x6 x7 e x9 x10 x11 x12)
    (fun e => h' d x1 x2 x3 x4 x5 x6 e x8 x9 x10 x11 x12)
lemma cov4 (h : Cov b0 b1 a0 a1 y0 y1 z0 z1 q0 m r0 r1) (h' : Cov b0 b1 a0 a1 y0 y1 z0 z1 m q1 r0 r1) :
    Cov b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 := fun d x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  (le_total (d.q*1048576) (m:ℝ)).elim (fun e => h d x1 x2 x3 x4 x5 x6 x7 x8 x9 e x11 x12)
    (fun e => h' d x1 x2 x3 x4 x5 x6 x7 x8 e x10 x11 x12)
lemma cov5 (h : Cov b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 m) (h' : Cov b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 m r1) :
    Cov b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 := fun d x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 =>
  (le_total (d.r*1048576) (m:ℝ)).elim (fun e => h d x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 e)
    (fun e => h' d x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 e x12)
end

lemma goSound (f : Nat) : ∀ (c b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 : Nat),
    go f c b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 ≠ 0 → Cov b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 := by
  induction f with
  | zero => intro c b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 h; exact (h (by rw [go])).elim
  | succ f ih =>
    intro c b0 b1 a0 a1 y0 y1 z0 z1 q0 q1 r0 r1 h
    have two (d x : Nat) (hh : cond (Nat.beq d 0) 0 x ≠ 0) : d ≠ 0 ∧ x ≠ 0 := by
      rcases hd : Nat.beq d 0 with _|_
      · rw [hd] at hh
        exact ⟨fun e => by rw [e] at hd; exact absurd hd (by decide),hh⟩
      · rw [hd] at hh
        exact absurd rfl hh
    unfold go at h
    simp only [forceEq] at h
    split at h
    · exact cov0 _ (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (two _ _ h).1) (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (two _ _ h).2)
    · exact cov1 _ (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (two _ _ h).1) (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (two _ _ h).2)
    · exact cov2 _ (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (two _ _ h).1) (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (two _ _ h).2)
    · exact cov3 _ (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (two _ _ h).1) (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (two _ _ h).2)
    · exact cov4 _ (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (two _ _ h).1) (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (two _ _ h).2)
    · exact cov5 _ (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (two _ _ h).1) (ih _ _ _ _ _ _ _ _ _ _ _ _ _ (two _ _ h).2)
    · apply fineSound
      by_contra hc
      rw [Bool.not_eq_true _ |>.mp hc] at h
      exact h rfl
end Scalar
