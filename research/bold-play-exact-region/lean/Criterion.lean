import Step
namespace Global
open Region
set_option maxHeartbeats 800000

/-- The zero-inflation inputs. The last field is the classical
Dubins–Savage theorem in one-step form. -/
structure ZeroGame (p w : ℝ) (H : ℝ → ℝ) : Prop where
  mono : Monotone H
  pos : ∀ x, 0 ≤ x → 0 ≤ H x
  sub : ∀ x, 0 ≤ x → x ≤ 1 → H x ≤ x
  goal : H 1 = 1
  low : ∀ x, 0 ≤ x → x ≤ 1 → H (p*x)=w*H x
  high : ∀ x, 0 ≤ x → x ≤ 1 → H (p+(1-p)*x)=w+(1-w)*H x
  ds : ∀ x y, 0 ≤ y → y ≤ x → x ≤ 1 →
    w*H x+(1-w)*H y ≤ H (p*x+(1-p)*y)

variable {a r w b p : ℝ} {B P H : ℝ → ℝ}
variable (h : Model a r w b B) (hp : Model a r p b P) (g : ZeroGame p w H)
variable (pos : ∀ x, 0 ≤ x → 0 ≤ B x) (pp : ∀ x, 0 ≤ x → 0 ≤ P x)
variable (fair : p*(1+r)=1) (mono : Monotone B) (mp : Monotone P)

include h hp g in
lemma dsOverflow : Overflow H := by
  obtain ⟨_,_,_,hw,hw1,_⟩ := facts h
  obtain ⟨_,_,_,hp0,hp1,_⟩ := facts hp
  have hq : 0 < 1-p := by linarith
  intro u v u0 v0 u1 v1 uv
  have x1 : p+(1-p)*u ≤ 1 := by nlinarith
  have yx : p*v ≤ p+(1-p)*u := by nlinarith
  have e := g.ds _ _ (by positivity) yx x1
  have S : u+v-1 ≤ 1 := by linarith
  have S0 : 0 ≤ u+v-1 := by linarith
  rw [show p*(p+(1-p)*u)+(1-p)*(p*v)=p+(1-p)*(p*(u+v-1)) by ring,
    g.high u u0 u1.le,g.low v v0 v1.le,
    g.high _ (by positivity) (by nlinarith),g.low _ S0 S] at e
  apply le_of_mul_le_mul_left _ (show 0 < w*(1-w) by
    exact mul_pos hw (by linarith))
  nlinarith only [e]

include h hp g pos pp in
lemma composition (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : B x=H (P x) := by
  obtain ⟨_,_,_,hw,hw1,_⟩ := facts h
  have hwq : 0 < 1-w := by linarith
  have it (n : ℕ) (z : ℝ) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
      |B z-H (P z)| ≤ 1*w^n := by
    induction n generalizing z with
    | zero =>
      rw [pow_zero,abs_le]
      have u := g.sub _ (pp z z0) (hp.cap z z0)
      constructor <;> linarith [pos z z0,h.cap z z0,g.pos _ (pp z z0),hp.cap z z0]
    | succ n ih =>
      rcases z1.eq_or_lt with e|e
      · rw [e,h.goal,hp.goal,g.goal,sub_self,abs_zero]
        positivity
      rcases Global.split h z z0 e with ⟨u,u0,u1,eu,bu⟩|⟨u,u0,u1,eu,bu⟩
      · rw [bu,eu,hp.low _ u0 u1.le,g.low _ (pp u u0) (hp.cap u u0),
          ← mul_sub,abs_mul,abs_of_pos hw,pow_succ']
        simpa using mul_le_mul_of_nonneg_left (ih u u0 u1.le) hw.le
      · rw [bu,eu,hp.high _ u0 (eu.symm.trans_lt e),g.high _ (pp u u0) (hp.cap u u0),
          add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hwq,pow_succ']
        nlinarith only [mul_le_mul_of_nonneg_left (ih u u0 u1.le) hwq.le,
          mul_le_mul_of_nonneg_right (show 1-w ≤ w by linarith [h.prob])
            (show 0 ≤ w^n by positivity)]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (contract hw1 zero_lt_one (fun n => it n x hx hx1)))

include h hp g pos pp fair in
lemma transferOverflow (br : b ≤ r) : Overflow B := by
  have ha := h.inflation
  intro x y x0 y0 x1 y1 xy
  have z0 : 0 ≤ x+y-1 := by linarith
  have z1 : x+y-1 < 1 := by linarith
  have U : P x+P y ≤ 1+P (x+y-1) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+a by positivity)
    nlinarith only [bound hp x x0 x1,bound hp y y0 y1,
      fairSmall hp pp fair br _ z0 z1]
  rw [composition h hp g pos pp x x0 x1.le, composition h hp g pos pp y y0 y1.le,
      composition h hp g pos pp _ z0 z1.le]
  have px := pp x x0
  have py := pp y y0
  rcases lt_or_ge (P x+P y) 1 with e|e
  · linarith [g.sub _ px (hp.cap x x0),g.sub _ py (hp.cap y y0),g.pos _ (pp _ z0)]
  have X : P x < 1 := by nlinarith [bound hp x x0 x1]
  have Y : P y < 1 := by nlinarith [bound hp y y0 y1]
  linarith [dsOverflow h hp g _ _ px py X Y e,
    g.mono (show P x+P y-1 ≤ P (x+y-1) by linarith)]

include h hp g pos pp fair mono mp in
theorem sufficient (test : Test r w b B) : Step r w b B 0 := by
  rcases lt_or_ge b r with l|l
  · exact direct h pos mono test (.inl (transferOverflow h hp g pos pp fair l.le))
  have T : Test r p b P := fun hlt => False.elim (not_lt.mpr l hlt)
  have I := direct hp pp mp T (.inr fair)
  intro x y y0 yx x1 f1
  obtain ⟨hr,hb,_,_⟩ := facts h
  have x0 := y0.trans yx
  have y1 := yx.trans_lt x1
  have f0 : 0 ≤ b*(x+r*y) := by positivity
  rw [composition h hp g pos pp x x0 x1.le,composition h hp g pos pp y y0 y1.le,
      composition h hp g pos pp _ f0 f1.le]
  have A := g.ds _ _ (pp y y0) (mp yx) (hp.cap x x0)
  have E : p*P x+(1-p)*P y ≤ P (b*(x+r*y)) := by linarith [I x y y0 yx x1 f1]
  exact sub_nonpos.mpr (A.trans (g.mono E))

include h mono in
lemma stakes (S : Step r w b B 0) (f s : ℝ) (f1 : f < 1) (s0 : 0 ≤ s) (sf : s ≤ f) :
    w*B ((f+r*s)/(1+a))+(1-w)*B ((f-s)/(1+a)) ≤ B f := by
  obtain ⟨hr,hb,hb1,hw,hw1,_⟩ := facts h
  have ha := h.inflation
  have hq : 0 < 1-w := by linarith
  let x := (f+r*s)/(1+a)
  let y := (f-s)/(1+a)
  have y0 : 0 ≤ y := div_nonneg (by linarith) (by positivity)
  have yx : y ≤ x := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have x0 := y0.trans yx
  have e : b*(x+r*y)=f := by
    unfold x y
    field_simp
    nlinarith only [congrArg (fun z => z*f) h.beta]
  change w*B x+(1-w)*B y ≤ B f
  rcases lt_or_ge x 1 with l|l
  · have T := S _ _ y0 yx l (e.trans_lt f1)
    rw [e] at T
    exact sub_nonpos.mp T
  have h1 : b+r*b*y < 1 := by nlinarith
  have L : b+r*b*y ≤ f := by nlinarith
  have M := mono L
  rw [h.high _ y0 h1] at M
  nlinarith [h.cap x x0]

include h hp g pos pp fair mono mp in
theorem criterion :
    (¬ Improvement a r w B) ↔
      (b ≥ r ∨ (1-w)^2*B ((1-r)/r^2) ≥ w*(2*w-1)) := by
  constructor
  · intro no
    by_cases e : b ≥ r
    · exact Or.inl e
    · right
      by_contra! bad
      exact no (Region.criterion h (by linarith) bad)
  · intro T
    have test : Test r w b B := by
      intro l
      rcases T with e|e
      · linarith
      · exact e
    have S := sufficient h hp g pos pp fair mono mp test
    rintro ⟨f,s,_,f1,s0,sf,better⟩
    exact not_lt.mpr (stakes h mono S f s f1 s0.le sf.le) better

#check Global.criterion
#print axioms Global.criterion
end Global
