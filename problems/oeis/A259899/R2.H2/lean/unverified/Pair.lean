import Poly
namespace HeightSwitch.Endpoints
open Real Bounds
noncomputable section

def limitR (s w a r : ℝ) :=
  (compute Nat.cast fdiv (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2) (4*(a^2*w)*r^2)
    0 0 0 0 0).2.2

lemma parameters {s a r w w' x e i j k : ℝ}
    (hs : 2 ≤ s) (hs' : s ≤ 3) (ha : 1 ≤ a) (hr : |r| ≤ a)
    (hw : |w| ≤ 8) (hw' : |w-w'| ≤ x) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : |e| ≤ 100*a^8) (hi : |i| ≤ 3) (hj : |j| ≤ 3) (hk : |k| ≤ 3) :
    let t := compute Nat.cast fdiv (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2)
      (4*(a^2*w)*r^2) x e i j k
    |t.1| ≤ 10^9*a^12*x ∧ |t.2.1| ≤ 10^9*a^12*x ∧
    |limitR s w' a r| ≤ 10^37*a^64 ∧ |t.2.2 - limitR s w' a r| ≤ 10^39*a^64*x := by
  have ha' : 0 < a := by linarith
  have hr' : r^2 ≤ a^2 := by simpa using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hw₁ : |w'| ≤ 9 := by
    rw [abs_le] at hw hw' ⊢
    constructor <;> linarith
  have bnd {u : ℝ} (hu : |u| ≤ 9) : |a^2*u+r^2| ≤ 10*a^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_nonneg (sq_nonneg r)]
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]
  have bndT {u v : ℝ} (hu : |u| ≤ v) :
      |4*(a^2*u)*r^2| ≤ 4*v*a^4 := by
    simp only [abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_nonneg (sq_nonneg r),
      abs_of_pos (by norm_num : (0:ℝ)<4)]
    have hv := (abs_nonneg _).trans hu
    calc
      _ ≤ 4*(a^2*v)*a^2 := by gcongr
      _ = _ := by ring
  have hw₂ : |w| ≤ 9 := by linarith
  have hs₂ : |s| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  apply computation
  · apply Cap.same ha hx
    rw [abs_mul,abs_of_nonneg (sq_nonneg a)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hs₂ (sq_nonneg a)]
  · refine ⟨ha,hx,by simpa using bnd hw₂,by simpa using bnd hw₁,?_⟩
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul,abs_of_nonneg (sq_nonneg a)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hw' (sq_nonneg a), mul_nonneg (sq_nonneg a) hx]
  · apply Cap.same ha hx
    push_cast
    linarith [bndT hs₂]
  · refine ⟨ha,hx,?_,?_,?_⟩
    · push_cast; linarith [bndT hw₂,show 0 ≤ a^4 by positivity]
    · push_cast; linarith [bndT hw₁,show 0 ≤ a^4 by positivity]
    · rw [← sub_mul,← mul_sub,← mul_sub]
      push_cast
      linarith [bndT hw',show 0 ≤ a^4*x by positivity]
  · exact ⟨ha,hx,by simpa [abs_of_nonneg hx] using hx',by simp,by simp [abs_of_nonneg hx]⟩
  · exact Cap.same ha hx (by simpa using he)
  · exact Cap.same ha hx (by simpa using hi)
  · exact Cap.same ha hx (by simpa using hj)
  · exact Cap.same ha hx (by simpa using hk)
set_option maxHeartbeats 1500000 in
lemma pair_bound {P₀ : ℝ → Prop} {z b D T x e c : ℝ}
    (h : ∀ i j k : ℝ, |i| ≤ 3 → |j| ≤ 3 → |k| ≤ 3 →
      let u := compute Nat.cast fdiv z b D T x e i j k
      |u.1| ≤ 1 ∧ u.2.1 ≤ 1 ∧ P₀ u.2.2) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, P₀ R ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R := by
  let d := D+x*T
  let v := z+b*x
  let A0 := -b-z*z/6
  let A1 := -(b*(v+z)+d)/6+v/12-v*(v*v+3*x*d)/15+x*e
  let B1 := -v/3+x*(1/12-(3*(v*v)+x*d)/15)
  let A := A0+x*A1
  let B := -1+x*B1
  let P := 4*(z*z)-12*z+3
  let E0 := (8*z-12)*b+4*D+14*z-6
  let E1 := 4*(b*b)+4*T+14*b+9/4
  let E := E0+x*E1
  let O0 := 8*z-12
  let O1 := 8*b+14
  let O := O0+x*O1
  let u := x*d*(B*B)
  let F (i : ℝ) := (T+d*B1*(B-1))/2+(d*d)*((B*B)*(B*B))/24*(1+u*i/30)
  let G (j : ℝ) := d*(B*B)/6*(1+u*j/20)
  let H (k : ℝ) := A1+(A*A)/2*(1+x*A*k/3)
  let M := E0+P*D/2-D*O0
  let N (i j : ℝ) := E1+E*D/2+(P+x*E)*F i-T*O0+d*(B1*O-O1+B*O*G j)
  let R (i j k : ℝ) := N i j+A0*(M+x*N i j)+H k*(P+x*(M+x*N i j))
  have hcpt (i j k : ℝ) :
      compute Nat.cast fdiv z b D T x e i j k = (x*A,u,R i j k) := by
    simp only [compute,fdiv,Nat.cast_ofNat,Nat.cast_one]
    rfl
  have h₀ := h 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  rw [hcpt] at h₀
  have hB : |c*B| ≤ 1 := by
    have hle : (c*B)^2 ≤ 1 := by rw [mul_pow,hc,pow_two B]; exact h₀.2.1
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨i,hi,hi'⟩ := cosh_jet _ hB
  obtain ⟨j,hj,hj'⟩ := sinh_jet _ hB
  obtain ⟨k,hk,hk'⟩ := exp_jet (x*A) h₀.1
  have hr := h i j k hi hj hk
  rw [hcpt] at hr
  refine ⟨R i j k,hr.2.2,?_⟩
  have hp (y : ℝ) (hy : y^2 = x*d) :
      sample x e (v+y) = exp (-z+x*A+y*B)*(P+x*E+y*O) :=
    congrArg₂ (· * ·) (congrArg exp (expo_split x e z b d y hy)) (quart_split x z b D T y hy)
  rw [sub_eq_add_neg (z+b*x),hp c hc,hp (-c) (by rwa [neg_sq]), neg_mul, neg_mul,
      mean_exp, cosh_expand x d D T B B1 i c hc rfl rfl hi',
      sinh_expand x d B j c hc hj',exp_expand x A A0 A1 k rfl hk']
  have he := inside_expand x d D T B B1 c P E E0 E1 O O0 O1 (F i) (G j) hc rfl rfl rfl rfl
  change exp (-z)*(1+x*A0+x^2*H k)*
    ((P+x*E)*(1+x*D/2+x^2*F i)+c*O*(c*B*(1+x*G j))) = _
  rw [he,mul_assoc,outer_expand, mul_add,localX_eq z x b D]
  rw [← mul_assoc]


def center (s w a r : ℝ) := exp (-(a^2*s))/exp (-s)*limitR s w a r
def allowance (s m a : ℝ) := 10^47*a^76*sharpWeight a / exp (-s) / m
variable {s m L a r w : ℝ}

lemma sample_bound (h : Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a)
    (hw : |L^2-s*m-w| ≤ m⁻¹) (hma : 10^9*a^12 ≤ m)
    {e : ℝ} (he : |e| ≤ 100*a^8) :
    |normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r) -
      center s w a r| ≤ allowance s m a := by
  have hm : 0 < m := by linarith [h.mmin]
  let z := a^2*s
  let b := a^2*(L^2-s*m)+r^2
  let c := 2*a*L*r/m
  let D := 4*z*r^2
  let T := 4*(a^2*(L^2-s*m))*r^2
  have hc : c^2 = m⁻¹*(D+m⁻¹*T) := by
    dsimp [c,D,T,z]
    field_simp
    ring
  have hsmall : 10^9*a^12*m⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hm, one_mul]; exact hma
  obtain ⟨R,hR,hr'⟩ := pair_bound (z := z) (b := b) (e := e)
    (P₀ := fun R => |R - limitR s w a r| ≤ 10^39*a^64*m⁻¹) (fun i j k hi hj hk => by
      have hb := parameters h.sl h.sr ha hr h.near hw (inv_pos.mpr hm).le
        (by rw [inv_eq_one_div,div_le_iff₀ hm]; linarith [h.mmin]) he hi hj hk
      exact ⟨hb.1.trans hsmall,(le_abs_self _).trans (hb.2.1.trans hsmall),hb.2.2.2⟩) hc
  have hp : qarg m (a*L+r) = z+b*m⁻¹+c := by
    unfold qarg
    dsimp [z,b,c]
    field_simp
    ring
  have hq : qarg m (a*L-r) = z+b*m⁻¹-c := by
    unfold qarg
    dsimp [z,b,c]
    field_simp
    ring
  have hlocal : localApprox s m L a r = localX z m⁻¹ b D := by
    unfold localApprox drift localTerm localX
    dsimp [D,b,z]
    ring
  rw [hp,hq,hlocal,hr',add_sub_cancel_left]
  rw [center,show normalizeAt s m*(exp (-z)*m⁻¹^2*R) =
      exp (-(a^2*s))/exp (-s)*R by unfold normalizeAt z; field_simp, ← mul_sub,
      abs_mul,abs_of_pos (by positivity : 0 < exp (-(a^2*s))/exp (-s))]
  have hu : 10^39*a^64 ≤ 10^47*a^76 := by
    have : 0 < a := by linarith
    gcongr <;> norm_num
  refine (mul_le_mul (div_le_div_of_nonneg_right h.weight (exp_pos (-s)).le)
    (hR.trans (mul_le_mul_of_nonneg_right hu (inv_pos.mpr hm).le)) (abs_nonneg _)
    (by unfold sharpWeight; positivity)).trans ?_
  unfold allowance
  exact le_of_eq (by ring)
