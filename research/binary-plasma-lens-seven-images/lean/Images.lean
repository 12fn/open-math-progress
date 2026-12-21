import Septic
noncomputable section
namespace Plasma
open Set

def V (p : Pt) := D p/U p
lemma vpos (p : Pt) : 0 < V p := div_pos (dpos p) (upos p)
lemma vprod (p : Pt) : D p = U p * V p := (mul_div_cancel₀ _ (upos p).ne').symm
lemma rp {v : ℝ} (hv : 0 < v) : 0 < R v := by unfold R; positivity
lemma mp {v : ℝ} (hv : 0 < v) : 0 < M v := by unfold M; positivity

def horizontal (p : Pt) (u v : ℝ) := p.1*(R v*u-1404)=2*v*u
def vertical (p : Pt) (v : ℝ) := 20*p.2*R v=323*v

lemma equations {p : Pt} {u v : ℝ} (hu : U p = u) (hd : D p = u*v) :
    p ∈ imgs ↔ horizontal p u v ∧ vertical p v := by
  have h := hu ▸ upos p
  have h' : u ≠ 0 := ne_of_gt h
  have hn : u*v ≠ 0 := hd ▸ (dpos p).ne'
  change F p = target ↔ _
  rw [F_eq, hu, hd, Prod.ext_iff]
  simp only [target,div_eq_iff hn,horizontal,vertical,R]
  constructor
  · rintro ⟨e,f⟩
    exact ⟨by linarith, mul_left_cancel₀ h' (by linarith)⟩
  · rintro ⟨e,f⟩
    exact ⟨by linarith, by linear_combination u/20*f⟩

lemma eliminate {u v : ℝ} (hq : Q u v = 0) (ht : T u v = 0) :
    A v * R v * u = M v ∧ P v = 0 := by
  have e := division u v
  rw [ht,hq] at e
  have h : A v * R v * u = M v := by linarith
  refine ⟨h,?_⟩
  have f := septic u v h
  rw [hq] at f; linarith

lemma forward {p : Pt} (hp : p ∈ imgs) :
    A (V p)*R (V p)*U p = M (V p) ∧ P (V p) = 0 := by
  obtain ⟨e,f⟩ := (equations rfl (vprod p)).mp hp
  unfold horizontal at e
  unfold vertical at f
  have x : 36*p.1^2 = U p*(U p-V p) := by linarith [dhigh p, vprod p]
  have y : U p^2-(36+V p)*U p = -36*(p.2^2+10) := by
    have uu : U p = p.1^2+p.2^2+10 := rfl
    linarith
  apply eliminate
  · unfold Q Y
    rw [y]
    linear_combination -36 * (20*p.2*R (V p)+323*V p) * f
  · apply mul_left_cancel₀ (upos p).ne'
    unfold T
    linear_combination 36*(p.1*(R (V p)*U p-1404)+2*V p*U p)*e -
      (R (V p)*U p-1404)^2*x

lemma recover {v : ℝ} (h : v ∈ roots7) : ∃ p ∈ imgs, V p = v := by
  obtain ⟨hv,hp⟩ := h
  have hr := rp hv
  have ha : A v ≠ 0 := by
    intro he
    have h0 : -351*P v = 400*M v^2-400*(36+v)*M v*A v*R v+36*Y v*A v^2 := by
      unfold P M A Y R; ring
    rw [he,hp] at h0
    nlinarith [sq_pos_of_pos (mp hv)]
  let u := M v / (A v*R v)
  have hm : A v*R v*u=M v := mul_div_cancel₀ _ (mul_ne_zero ha hr.ne')
  have hq : Q u v = 0 := by
    have t := septic u v hm
    rw [hp, mul_zero] at t
    exact (mul_eq_zero.mp t).resolve_left (pow_ne_zero 2 ha)
  have ht : T u v = 0 := by
    have e := division u v
    rw [hq,hm] at e
    apply (mul_eq_zero.mp (show 400*R v*T u v=0 by linarith)).resolve_left
    positivity
  have hu : 0 < u := by
    by_contra! h
    have hy : 0 < Y v := by unfold Y; positivity
    have h1 : 0 ≤ u^2-(36+v)*u :=
      sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (sq_nonneg _))
    unfold Q at hq
    exact (by positivity : 0 < 400*R v ^ 2*(u^2-(36+v)*u)+36*Y v).ne hq.symm
  unfold T at ht
  have hn : R v*u-1404 ≠ 0 := by
    intro he
    rw [he] at ht
    linarith [show 0 < 144*v^2*u by positivity]
  let p : Pt := (2*v*u/(R v*u-1404),323*v/(20*R v))
  have ex : p.1*(R v*u-1404)=2*v*u := div_mul_cancel₀ _ hn
  have ey : 20*p.2*R v=323*v := by
    change 20*(323*v/(20*R v))*R v=_
    field_simp
  have x : 36*p.1^2 = u*(u-v) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    linear_combination 36*(p.1*(R v*u-1404)+2*v*u)*ex - u*ht
  have he : U p = u := by
    apply mul_left_cancel₀ (show 400*R v^2 ≠ 0 by positivity)
    unfold U
    unfold Q Y at hq
    linear_combination hq/36 + (400*R v^2/36)*x + (20*p.2*R v+323*v)*ey
  have hd : D p = u*v := by unfold D; rw [he,x]; ring
  refine ⟨p, (equations he hd).mpr ⟨ex,ey⟩, ?_⟩
  unfold V; rw [he,hd]; field_simp

lemma regular {p : Pt} (hp : p ∈ imgs) : J p ≠ 0 := by
  intro h
  obtain ⟨hm,h7⟩ := forward hp
  have hk := (critical p).mp h
  rw [vprod p] at hk
  have e := certS _ _ hm
  rw [hk,mul_zero] at e
  exact coprime _ h7 ((mul_eq_zero.mp e.symm).resolve_left (upos p).ne')

lemma uniqueImage {p q : Pt} (hp : p ∈ imgs) (hq : q ∈ imgs) (hv : V p=V q) : p=q := by
  have a := (forward hp).1
  have b := (forward hq).1
  rw [← hv] at b
  have hn : A (V p)*R (V p) ≠ 0 := by
    intro e
    rw [e,zero_mul] at a
    exact (mp (vpos p)).ne a
  have hu := mul_left_cancel₀ hn (a.trans b.symm)
  obtain ⟨x,y⟩ := (equations rfl (vprod p)).mp hp
  obtain ⟨x',y'⟩ := (equations rfl (vprod q)).mp hq
  rw [← hv,← hu] at x'
  rw [← hv] at y'
  unfold horizontal at x x'
  unfold vertical at y y'
  have hd : R (V p)*U p-1404 ≠ 0 := by
    intro e
    rw [e,mul_zero] at x
    have := vpos p
    have := upos p
    exact (show 0 < 2*V p*U p by positivity).ne x
  exact Prod.ext (mul_right_cancel₀ hd (x.trans x'.symm))
    (mul_left_cancel₀ (by norm_num : (20:ℝ) ≠ 0)
      (mul_right_cancel₀ (rp (vpos p)).ne' (y.trans y'.symm)))

theorem imageCount : imgs.ncard = 7 := by
  rw [← seven]
  exact ncard_congr (fun p _ => V p) (fun p h => ⟨vpos p,(forward h).2⟩)
    (fun _ _ hp hq => uniqueImage hp hq) (fun _ hv => by obtain ⟨p,h,e⟩ := recover hv; exact ⟨p,h,e⟩)

end Plasma
