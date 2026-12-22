import Count

open Set
namespace Wedge
noncomputable section

structure Params where
  s : ℝ
  b : ℝ
  hs : 0 < s
  hs' : s < 1/20
  hb : 0 < b
  hb' : b < 1/10

namespace Params
variable (p : Params)
def N (x : ℝ) := (x+2)^3*(1-p.s-p.b*x)
def V (x : ℝ) := x*((1-p.b)*x-p.s)
def F (x : ℝ) := p.N x / p.V x
def P (L x : ℝ) := L*p.V x - p.N x
def roots (L : ℝ) := {x | 0 < x ∧ p.P L x = 0}
def R := 2/p.b
def A := 2*p.b*(1-p.b)
def B := (1-p.s+2*p.b)*(1-p.b)+3*p.b*p.s
def C := -2*(1-p.s)*(p.s+2*(1-p.b))
def D := 2*(1-p.s)*p.s
def H (x : ℝ) := -p.A*x^3+p.B*x^2+p.C*x+p.D
def Δ := p.B^2*p.C^2+4*p.A*p.C^3-4*p.B^3*p.D-27*p.A^2*p.D^2-18*p.A*p.B*p.C*p.D

lemma vp {x : ℝ} (hx : 1 ≤ x) : 0 < p.V x := by
  unfold V
  apply mul_pos (by linarith)
  nlinarith [p.hb',p.hs']

lemma Fone : p.F 1 = 27 := by
  rw [F, div_eq_iff (p.vp le_rfl).ne']
  unfold N V
  ring

lemma Rend (L : ℝ) (hL : 0 < L) : p.F p.R < L := by
  have h := p.hb
  have r : 1 < p.R := by rw [R,lt_div_iff₀ h]; linarith [p.hb']
  rw [F,div_lt_iff₀ (p.vp r.le)]
  apply lt_trans _ (mul_pos hL (p.vp r.le))
  unfold N
  apply mul_neg_of_pos_of_neg (by positivity)
  have : p.b*p.R = 2 := by rw [R]; field_simp
  linarith [p.hs]

lemma restrict {L : ℝ} (hL : 0 < L) (hL' : L < 27) :
    p.roots L = fiber p.F L 1 p.R := by
  ext x
  have h := p.hb
  constructor
  · rintro ⟨hx,hp⟩
    have H : L*p.V x = p.N x := sub_eq_zero.mp hp
    have x1 : 1 < x := by
      by_contra! h1
      have hn : 0 < p.N x := by
        unfold N
        apply mul_pos (by positivity)
        nlinarith [p.hb',p.hs']
      have hv : 0 < p.V x := pos_of_mul_pos_right (H.symm ▸ hn : 0 < L*p.V x) hL.le
      have E : p.N x - 27*p.V x =
          (1-x)*(27*x + (1-p.s-p.b*x)*(1-x)*(x+8)) := by
        unfold N V
        ring
      have he : 0 ≤ p.N x - 27*p.V x := by
        rw [E]
        have u : 0 ≤ 1-p.s-p.b*x := by nlinarith [p.hb',p.hs']
        have v := sub_nonneg.mpr h1
        positivity
      nlinarith
    have xr : x ≤ p.R := by
      rw [R,le_div_iff₀ h]
      by_contra! he
      have hh := mul_pos hL (p.vp x1.le)
      rw [H,N] at hh
      exact (mul_neg_of_pos_of_neg (show 0 < (x+2)^3 by positivity)
        (show 1-p.s-p.b*x < 0 by linarith [p.hs])).not_ge hh.le
    exact ⟨⟨x1,xr⟩,(div_eq_iff (p.vp x1.le).ne').mpr H.symm⟩
  · rintro ⟨⟨hx,_⟩,he⟩
    exact ⟨by linarith,sub_eq_zero.mpr ((div_eq_iff (p.vp hx.le).ne').mp he).symm⟩

lemma derivF {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt p.F ((x+2)^2*p.H x / p.V x ^ 2) x := by
  have i := hasDerivAt_id' x
  have n := ((i.add_const 2).fun_pow 3).fun_mul
    ((hasDerivAt_const x (1-p.s)).sub (i.const_mul p.b))
  have v := i.fun_mul ((i.const_mul (1-p.b)).sub_const p.s)
  convert n.div v (p.vp hx).ne' using 1 <;> try rfl
  unfold H A B C D V
  norm_num
  ring

lemma cont : ContinuousOn p.F (Icc 1 p.R) :=
  fun _ hx => (p.derivF hx.1).continuousAt.continuousWithinAt

lemma down {a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ p.R) (hn : ∀ x ∈ Ioo a b, p.H x < 0) :
    StrictAntiOn p.F (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (p.cont.mono (Icc_subset_Icc ha hb))
  rw [interior_Icc]
  intro x hx
  have h := ha.trans hx.1.le
  rw [(p.derivF h).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos (by linarith) _) (hn x hx))
    (pow_pos (p.vp h) _)

lemma up {a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ p.R) (hn : ∀ x ∈ Ioo a b, 0 < p.H x) :
    StrictMonoOn p.F (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (p.cont.mono (Icc_subset_Icc ha hb))
  rw [interior_Icc]
  intro x hx
  have h := ha.trans hx.1.le
  rw [(p.derivF h).deriv]
  exact div_pos (mul_pos (pow_pos (by linarith) _) (hn x hx)) (pow_pos (p.vp h) _)

end Params
end
end Wedge
