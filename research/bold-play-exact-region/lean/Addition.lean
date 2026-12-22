import Bounds

namespace Global
open Region
set_option maxHeartbeats 800000

def AddBound (B : ℝ → ℝ) (N : ℝ) :=
  ∀ x y, 0 ≤ x → 0 ≤ y → x+y < 1 → B x+B y-B (x+y) ≤ N

def DilBound (r w : ℝ) (B : ℝ → ℝ) (N : ℝ) :=
  ∀ z, 0 ≤ z → z < 1 → w*B (r*z)-(1-w)*B z ≤ N/2

def Overflow (B : ℝ → ℝ) :=
  ∀ x y, 0 ≤ x → 0 ≤ y → x < 1 → y < 1 → 1 ≤ x+y →
    B x+B y ≤ 1+B (x+y-1)

def Test (r w b : ℝ) (B : ℝ → ℝ) :=
  b < r → w*(2*w-1) ≤ (1-w)^2 * B ((1-r)/r^2)

variable {a r w b : ℝ} {B : ℝ → ℝ}
variable (h : Model a r w b B)
include h

lemma lowArg {x : ℝ} (hx : 0 ≤ x) (e : x < b) :
    ∃ u, 0 ≤ u ∧ u < 1 ∧ x = b*u ∧ B x = w*B u := by
  obtain ⟨hr,hb,hb1,_⟩ := facts h
  rcases split h x hx (e.trans hb1) with l|⟨v, hv,_,eq,_⟩
  · exact l
  · nlinarith [mul_nonneg (mul_nonneg hr.le hb.le) hv]

lemma highArg {x : ℝ} (e : b ≤ x) (e1 : x < 1) :
    ∃ u, 0 ≤ u ∧ u < 1 ∧ x = b+r*b*u ∧ B x = w+(1-w)*B u := by
  obtain ⟨hr,hb,hb1,_⟩ := facts h
  rcases split h x (hb.le.trans e) e1 with ⟨v,_,hv,eq,_⟩|l
  · nlinarith
  · exact l

lemma dilationStep (pos : ∀ x, 0 ≤ x → 0 ≤ B x) (test : Test r w b B)
    {N k : ℝ} (hn : 0 ≤ N) (kw : w ≤ k) (kq : 1-w+1/2 ≤ k)
    (A : AddBound B N) (C : DilBound r w B N) : DilBound r w B (k*N) := by
  obtain ⟨hr,hb,hb1,hw,hw1,_⟩ := facts h
  have hq : 0 < 1-w := by linarith
  intro z hz hz1
  rcases lt_or_ge z b with e|e
  · obtain ⟨u,u0,u1,eu,bu⟩ := lowArg h hz e
    have ru : r*u ≤ 1 := by nlinarith [h.small]
    rw [bu,eu,show r*(b*u) = b*(r*u) by ring,h.low _ (by positivity) ru]
    nlinarith only [mul_le_mul_of_nonneg_left (C u u0 u1) hw.le,
      mul_le_mul_of_nonneg_right kw hn]
  obtain ⟨u,u0,u1,eu,bu⟩ := highArg h e hz1
  rcases lt_or_ge (r*z) b with g|g
  · have eq : r*z=b*(r+r^2*u) := by rw [eu]; ring
    have hc : r+r^2*u < 1 := lt_of_mul_lt_mul_left (by rw [← eq]; nlinarith) hb.le
    rw [bu,eq,h.low _ (by positivity) hc.le]
    have hk := hw.trans_le kw
    linarith [crossing h pos u u0 u1 hc, mul_nonneg hk.le hn]
  have rz : r*z < r := by nlinarith
  obtain ⟨v,v0,_,ev,bv⟩ := highArg h g (rz.trans h.small)
  let d := (1-r)/r^2
  have hd : 0 ≤ d := div_nonneg (by linarith [h.small]) (by positivity)
  have E : u=d+v/r := by
    apply mul_left_cancel₀ (show r^2*b ≠ 0 by positivity)
    unfold d
    rw [show r^2*b*((1-r)/r^2+v/r) = b*(1-r)+r*b*v by field_simp]
    nlinarith only [ev,congrArg (fun s => r*s) eu]
  have V := div_nonneg v0 hr.le
  have H := C (v/r) V (by linarith)
  rw [mul_div_cancel₀ _ hr.ne'] at H
  have U := A d (v/r) hd V (by linarith)
  rw [← E] at U
  have T : w*(2*w-1) ≤ (1-w)^2*B d := test (g.trans_lt rz)
  rw [bu,bv]
  have small : (1-w)+2*(1-w)^2 ≤ k := by nlinarith [h.prob]
  nlinarith only [mul_le_mul_of_nonneg_left H hq.le,
    mul_le_mul_of_nonneg_left U (sq_nonneg (1-w)),T,
    mul_le_mul_of_nonneg_right small hn]

lemma addStep (cover : Overflow B ∨ w*(1+r)=1)
    {N k : ℝ} (hn : 0 ≤ N) (kw : w ≤ k) (kq : 1-w+1/2 ≤ k)
    (pos : ∀ x, 0 ≤ x → 0 ≤ B x)
    (A : AddBound B N) (C : DilBound r w B N) : AddBound B (k*N) := by
  obtain ⟨hr,hb,hb1,hw,hw1,_⟩ := facts h
  have ha := h.inflation
  have hq : 0 < 1-w := by linarith
  suffices ord : ∀ x y, 0 ≤ x → 0 ≤ y → x+y < 1 → y ≤ x →
      B x+B y-B (x+y) ≤ k*N by
    intro x y x0 y0 xy
    rcases le_total y x with l|l
    · exact ord x y x0 y0 xy l
    · rw [add_comm (B x),add_comm x]
      exact ord y x y0 x0 (by linarith) l
  intro x y x0 y0 xy yx
  by_cases xb : b ≤ x
  · obtain ⟨u,u0,u1,eu,bu⟩ := highArg h xb (by linarith)
    let z := y/(r*b)
    have z0 : 0 ≤ z := div_nonneg y0 (by positivity)
    have ey : r*b*z=y := mul_div_cancel₀ _ (by positivity)
    have ee : b+r*b*(u+z)=x+y := by nlinarith only [eu,ey]
    have uz : u+z < 1 := lt_of_mul_lt_mul_left
      (show r*b*(u+z) < r*b*1 by linarith [h.beta]) (by positivity)
    have z1 : z < 1 := by linarith
    have H := h.high (u+z) (by positivity) (ee.trans_lt xy)
    rw [ee] at H
    have Y := h.low (r*z) (by positivity) (by nlinarith [h.small])
    rw [show b*(r*z)=y by nlinarith only [ey]] at Y
    rw [H,Y,bu]
    nlinarith only [mul_le_mul_of_nonneg_left (A u z u0 z0 uz) hq.le,C z z0 z1,
      mul_le_mul_of_nonneg_right kq hn]
  obtain ⟨X,X0,X1,ex,bx⟩ := lowArg h x0 (by linarith)
  obtain ⟨Y,Y0,Y1,ey,by'⟩ := lowArg h y0 (by linarith)
  have ee : x+y=b*(X+Y) := by rw [ex,ey]; ring
  rcases lt_or_ge (X+Y) 1 with l|l
  · rw [bx,by',ee,h.low _ (by positivity) l.le]
    nlinarith only [mul_le_mul_of_nonneg_left (A X Y X0 Y0 l) hw.le,
      mul_le_mul_of_nonneg_right kw hn]
  let z := (X+Y-1)/r
  have z0 : 0 ≤ z := div_nonneg (by linarith) hr.le
  have H : r*z=X+Y-1 := mul_div_cancel₀ _ hr.ne'
  have E : b+r*b*z=x+y := by nlinarith only [ee,congrArg (fun s => b*s) H]
  have z1 : z < 1 := lt_of_mul_lt_mul_left
    (show r*b*z < r*b*1 by linarith [h.beta]) (by positivity)
  have Z := h.high _ z0 (E.trans_lt xy)
  rw [E] at Z
  rw [bx,by',Z]
  rcases cover with o|fair
  · have U := o X Y X0 Y0 X1 Y1 l
    rw [← H] at U
    nlinarith only [C z z0 z1,mul_le_mul_of_nonneg_left U hw.le,
      mul_le_mul_of_nonneg_right (show 1/2 ≤ k by linarith) hn]
  · have U : B X+B Y-1 ≤ r*B z := by
      apply le_of_mul_le_mul_left _ (show 0 < 1+a by positivity)
      nlinarith only [bound h X X0 X1,bound h Y Y0 Y1,fairAll h pos fair z z0 z1,H]
    have hk := hw.trans_le kw
    nlinarith only [mul_le_mul_of_nonneg_left U hw.le,congrArg (fun s => s*B z) fair,
      mul_nonneg hk.le hn]

theorem addition (pos : ∀ x, 0 ≤ x → 0 ≤ B x) (test : Test r w b B)
    (cover : Overflow B ∨ w*(1+r)=1) : AddBound B 0 := by
  obtain ⟨hr,hb,hb1,hw,hw1,_⟩ := facts h
  let k := max w (1-w+1/2)
  have kw : w ≤ k := le_max_left _ _
  have kq : 1-w+1/2 ≤ k := le_max_right _ _
  have hk := hw.trans_le kw
  have hk1 : k < 1 := max_lt hw1 (by linarith [h.prob])
  have it (n : ℕ) : AddBound B (2*k^n) ∧ DilBound r w B (2*k^n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      constructor
      · intro x y x0 y0 _
        linarith [h.cap x x0,h.cap y y0,pos (x+y) (by positivity)]
      · intro z z0 _
        nlinarith [mul_le_mul_of_nonneg_left (h.cap (r*z) (by positivity)) hw.le,
          mul_nonneg (show 0 ≤ 1-w by linarith) (pos z z0)]
    | succ n ih =>
      rw [show 2*k^(n+1) = k*(2*k^n) by rw [pow_succ]; ring]
      exact ⟨addStep h cover (by positivity) kw kq pos ih.1 ih.2,
        dilationStep h pos test (by positivity) kw kq ih.1 ih.2⟩
  intro x y x0 y0 xy
  exact contract hk1 (by norm_num : (0:ℝ)<2) (fun n => (it n).1 x y x0 y0 xy)
end Global
