import ShortBasis
namespace FourSquareRefinement.Spin

structure Reduced (v p q : Point) (a b D : ℤ) : Prop where
  cp : p.Q=0
  cq : q.Q=0
  polar : p.polar q=0
  eqn : p.comb q a b=v
  det : p.N*q.N-(p.dot q)^2=D
  pos : 0 < D
  small : D ≤ 12*v.N
  unit : ¬3 ∣ D
  left : 0 < p.N
  ordered : p.N ≤ q.N
  center : 2*|p.dot q| ≤ p.N
  bound : 3*p.N^2 ≤ 4*D

theorem planeBound {v : Point} (hv : v.Q=0) (hn : 0 < v.N) :
    ∃ p q : Point, ∃ a b D : ℤ, Reduced v p q a b D := by
  obtain ⟨f,hc,_,_,hK,hb,hu⟩ := shortK hv hn
  obtain ⟨p,q,a,b,hp,hq,he,hd⟩ := basis hc
  let D := p.N*q.N-(p.dot q)^2
  have hd' : 4*D=f.K ∨ D=f.K := hd
  have h₁ : 0 < D := by omega
  have h₂ : D ≤ 12*v.N := by omega
  have h₃ : ¬3 ∣ D := by omega
  obtain ⟨x,y,⟨hx,hy,hxy,u,w,hw⟩,hx',h₄,h₅,h₆⟩ :=
    gauss (f:=f) (v:=v) h₁ p q ⟨hp,hq,rfl,a,b,he⟩
  exact ⟨x,y,u,w,D,cone hx.choose_spec,cone hy.choose_spec,copolar hx hy,
    hw,hxy,h₁,h₂,h₃,hx',h₄,h₅,h₆⟩

variable {v p q : Point} {a b D : ℤ}

lemma Reduced.norm (h : Reduced v p q a b D) :
    v.N=a^2*p.N+2*a*b*(p.dot q)+b^2*q.N := by rw [← h.eqn,Point.norm_comb]

lemma Reduced.linear (h : Reduced v p q a b D) :
    p.dot v=a*p.N+b*p.dot q ∧ q.dot v=a*p.dot q+b*q.N := by
  rw [← h.eqn]
  simp only [Point.dot,Point.comb,Point.N]
  constructor <;> ring

lemma Reduced.disc (h : Reduced v p q a b D) :
    p.N*v.N-(p.dot v)^2=b^2*D := by
  rw [h.norm,h.linear.1,← h.det]
  ring

lemma Reduced.coef (h : Reduced v p q a b D) :
    3*b^2*q.N ≤ 4*v.N := by
  have h₁ : (2*(p.dot q))^2 ≤ p.N^2 := by
    rw [← sq_abs (2*(p.dot q)),abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
    have h₂ := h.center
    gcongr
  have h₂ : 3*p.N*q.N ≤ 4*D := by
    nlinarith [h.det,h.ordered,h.left]
  apply le_of_mul_le_mul_left _ h.left
  nlinarith only [h.disc,mul_le_mul_of_nonneg_left h₂ (sq_nonneg b),sq_nonneg (p.dot v)]

lemma Reduced.short (h : Reduced v p q a b D) : p.N^2 ≤ 16*v.N := by
  linarith [h.small,h.bound]

end FourSquareRefinement.Spin
