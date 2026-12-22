import Addition
namespace Global
open Region
set_option maxHeartbeats 800000

def Step (r w b : ℝ) (B : ℝ → ℝ) (N : ℝ) :=
  ∀ x y, 0 ≤ y → y ≤ x → x < 1 → b*(x+r*y) < 1 →
    w*B x+(1-w)*B y - B (b*(x+r*y)) ≤ N

variable {a r w b : ℝ} {B : ℝ → ℝ}
variable (h : Model a r w b B) (pos : ∀ x, 0 ≤ x → 0 ≤ B x) (mono : Monotone B)
include h pos mono

lemma mixed (A : AddBound B 0) (cover : Overflow B ∨ w*(1+r)=1)
    (u v : ℝ) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (u1 : u < 1) (v1 : v < 1)
    (x1 : b+r*b*u < 1) (f1 : b*(b+r*b*(u+v)) < 1) :
    w*(w+(1-w)*B u)+(1-w)*(w*B v) ≤ B (b*(b+r*b*(u+v))) := by
  obtain ⟨hr,hb,hb1,hw,hw1,_⟩ := facts h
  have ha := h.inflation
  have hq : 0 < 1-w := by linarith
  have rb : 0 < r*b := by positivity
  let t := (1-b)/(r*b)
  have et : r*b*t=1-b := mul_div_cancel₀ _ rb.ne'
  have ut : u < t := lt_of_mul_lt_mul_left (by linarith) rb.le
  have t1 : t < 1 := lt_of_mul_lt_mul_left (by linarith [h.beta]) rb.le
  rcases lt_or_ge (u+v) t with l|l
  · have E : b+r*b*(u+v) < 1 := by linarith [mul_lt_mul_of_pos_left l rb]
    rw [h.low _ (by positivity) E.le,h.high _ (by positivity) E]
    nlinarith only [mul_le_mul_of_nonneg_left (A _ _ u0 v0 (l.trans t1))
      (show 0 ≤ w*(1-w) by positivity)]
  let z := u+v-t
  have z0 : 0 ≤ z := by unfold z; linarith
  have z1 : z < 1 := by unfold z; linarith
  have Z : b+r*b*(b*z)=b*(b+r*b*(u+v)) := by
    unfold z
    nlinarith only [congrArg (fun s => b*s) et]
  have H := h.high _ (by positivity) (Z.trans_lt f1)
  rw [Z,h.low _ z0 z1.le] at H
  rw [H]
  have M : B u+B v ≤ 1+B z := by
    rcases cover with o|fair
    · rcases lt_or_ge (u+v) 1 with e|e
      · linarith [A _ _ u0 v0 e,h.cap (u+v) (by positivity),pos z z0]
      · linarith [o _ _ u0 v0 u1 v1 e,mono (show u+v-1 ≤ z by unfold z; linarith)]
    · have U : r*(1-t) ≥ a := by
        apply le_of_mul_le_mul_left _ hb
        nlinarith only [et,h.beta,mul_le_mul_of_nonneg_right hb1.le ha.le]
      apply le_of_mul_le_mul_left _ (show 0 < r*(1+a) by positivity)
      have e := fairAll h pos fair z z0 z1
      unfold z at *
      nlinarith only [mul_le_mul_of_nonneg_left (bound h u u0 u1) hr.le,
        mul_le_mul_of_nonneg_left (bound h v v0 v1) hr.le,e,U,mul_pos hr ha]
  nlinarith only [mul_le_mul_of_nonneg_left M (show 0 ≤ w*(1-w) by positivity)]

lemma reduce (A : AddBound B 0) (cover : Overflow B ∨ w*(1+r)=1) :
    Step r w b B 0 := by
  obtain ⟨hr,hb,hb1,hw,hw1,_⟩ := facts h
  have ha := h.inflation
  have hq : 0 < 1-w := by linarith
  have rb : 0 < r*b := by positivity
  have it (n : ℕ) : Step r w b B (1*w^n) := by
    induction n with
    | zero =>
      intro x y y0 yx _ _
      have x0 := y0.trans yx
      rw [pow_zero]
      nlinarith only [mul_le_mul_of_nonneg_left (h.cap x x0) hw.le,
        mul_le_mul_of_nonneg_left (h.cap y y0) hq.le,pos (b*(x+r*y)) (by positivity)]
    | succ n ih =>
      intro x y y0 yx x1 f1
      have x0 := y0.trans yx
      have y1 := yx.trans_lt x1
      have wn : 0 ≤ 1*w^(n+1) := by positivity
      rcases lt_or_ge x b with e|e
      · obtain ⟨X,X0,X1,ex,bx⟩ := lowArg h x0 e
        obtain ⟨Y,Y0,Y1,ey,by'⟩ := lowArg h y0 (yx.trans_lt e)
        rcases lt_or_ge (x+r*y) 1 with g|g
        · have E : b*(X+r*Y)=x+r*y := by rw [ex,ey]; ring
          have L : Y ≤ X := le_of_mul_le_mul_left (by linarith) hb
          have H := ih X Y Y0 L X1 (E.trans_lt g)
          rw [E] at H
          rw [bx,by',h.low _ (by positivity) g.le,pow_succ]
          nlinarith only [mul_le_mul_of_nonneg_left H hw.le]
        · have H : w ≤ B (b*(x+r*y)) := by
            have hb' : B b=w := by simpa [h.goal] using h.low 1 (by linarith) le_rfl
            exact hb'.symm.trans_le (mono (by nlinarith))
          rw [bx,by']
          nlinarith only [H,wn,mul_le_mul_of_nonneg_left (h.cap X X0) (sq_nonneg w),
            mul_le_mul_of_nonneg_left (h.cap Y Y0) (show 0 ≤ (1-w)*w by positivity)]
      obtain ⟨u,u0,u1,eu,bu⟩ := highArg h e x1
      rcases lt_or_ge y b with l|l
      · obtain ⟨v,v0,v1,ev,bv⟩ := lowArg h y0 l
        have ee : x+r*y=b+r*b*(u+v) := by rw [eu,ev]; ring
        rw [ee] at f1
        rw [bu,bv,ee]
        linarith [mixed h pos mono A cover u v u0 v0 u1 v1 (eu.symm.trans_lt x1) f1]
      obtain ⟨v,v0,v1,ev,bv⟩ := highArg h l y1
      let F := b*(u+r*v)
      let U := a/r+F
      have F0 : 0 ≤ F := by unfold F; positivity
      have FU : F ≤ U := le_add_of_nonneg_left (by positivity)
      have U0 := F0.trans FU
      have E : b+r*b*U=b*(x+r*y) := by
        unfold U F
        rw [eu,ev,mul_add (r*b),show r*b*(a/r)=b*a by field_simp]
        nlinarith only [congrArg (fun s => b*s) h.beta]
      have U1 : U < 1 := lt_of_mul_lt_mul_left (by linarith [h.beta]) rb.le
      have L : v ≤ u := le_of_mul_le_mul_left (by linarith) rb
      have H := h.high _ U0 (E.trans_lt f1)
      rw [E] at H
      have I : w*B u+(1-w)*B v-B F ≤ 1*w^n := ih u v v0 L u1 (FU.trans_lt U1)
      rw [bu,bv,H,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left I hq.le,
        mul_le_mul_of_nonneg_left (mono FU) hq.le,
        mul_le_mul_of_nonneg_right (show 1-w ≤ w by linarith [h.prob])
          (show 0 ≤ w^n by positivity)]
  intro x y y0 yx x1 f1
  exact contract hw1 zero_lt_one (fun n => it n x y y0 yx x1 f1)

theorem direct (test : Test r w b B) (cover : Overflow B ∨ w*(1+r)=1) :
    Step r w b B 0 :=
  reduce h pos mono (addition h pos test cover) cover
end Global
