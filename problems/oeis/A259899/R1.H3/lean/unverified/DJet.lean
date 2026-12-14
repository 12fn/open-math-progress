import DGrade
open Real
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds

abbrev evalJet := compute Nat.cast fdiv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
lemma eval_grade {B x z b b' D T T' e i j k : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hi : Grade B x 1 i i)
    (hj : Grade B x 1 j j)
    (hk : Grade B x 1 k k) :
    let v := evalJet z b D T x e i j k
    let w := evalJet z b' D T' 0 e i j k
    Grade B x 10 v.1 w.1 ∧ Grade B x 21 v.2.1 w.2.1 ∧ Grade B x 114 v.2.2 w.2.2 := by
  have hd := (hD.add (hx.mul hT))
  have hv := (hz.add (hb.mul hx))
  have hA0 := ((hb.neg).sub ((hz.mul hz).div 6 (by decide)))
  have hA1 := (((((((hb.mul (hv.add hz)).add hd).neg).div 6 (by decide)).add (hv.div 12 (by decide))).sub ((hv.mul ((hv.mul hv).add (((Grade.whole hz.base hx.pos 3 (by decide)).mul hx).mul hd))).div 15 (by decide))).add (hx.mul he))
  have hB1 := (((hv.neg).div 3 (by decide)).add (hx.mul (((Grade.whole hz.base hx.pos 1 (by decide)).div 12 (by decide)).sub ((((Grade.whole hz.base hx.pos 3 (by decide)).mul (hv.mul hv)).add (hx.mul hd)).div 15 (by decide)))))
  have hA := (hA0.add (hx.mul hA1))
  have hB := (((Grade.whole hz.base hx.pos 1 (by decide)).neg).add (hx.mul hB1))
  have hP := ((((Grade.whole hz.base hx.pos 4 (by decide)).mul (hz.mul hz)).sub ((Grade.whole hz.base hx.pos 12 (by decide)).mul hz)).add (Grade.whole hz.base hx.pos 3 (by decide)))
  have hE0 := (((((((Grade.whole hz.base hx.pos 8 (by decide)).mul hz).sub (Grade.whole hz.base hx.pos 12 (by decide))).mul hb).add ((Grade.whole hz.base hx.pos 4 (by decide)).mul hD)).add ((Grade.whole hz.base hx.pos 14 (by decide)).mul hz)).sub (Grade.whole hz.base hx.pos 6 (by decide)))
  have hE1 := (((((Grade.whole hz.base hx.pos 4 (by decide)).mul (hb.mul hb)).add ((Grade.whole hz.base hx.pos 4 (by decide)).mul hT)).add ((Grade.whole hz.base hx.pos 14 (by decide)).mul hb)).add ((Grade.whole hz.base hx.pos 9 (by decide)).div 4 (by decide)))
  have hE := (hE0.add (hx.mul hE1))
  have hO0 := (((Grade.whole hz.base hx.pos 8 (by decide)).mul hz).sub (Grade.whole hz.base hx.pos 12 (by decide)))
  have hO1 := (((Grade.whole hz.base hx.pos 8 (by decide)).mul hb).add (Grade.whole hz.base hx.pos 14 (by decide)))
  have hO := (hO0.add (hx.mul hO1))
  have hu := ((hx.mul hd).mul (hB.mul hB))
  have hF := (((hT.add ((hd.mul hB1).mul (hB.sub (Grade.whole hz.base hx.pos 1 (by decide))))).div 2 (by decide)).add ((((hd.mul hd).mul ((hB.mul hB).mul (hB.mul hB))).div 24 (by decide)).mul ((Grade.whole hz.base hx.pos 1 (by decide)).add ((hu.mul hi).div 30 (by decide)))))
  have hG := (((hd.mul (hB.mul hB)).div 6 (by decide)).mul ((Grade.whole hz.base hx.pos 1 (by decide)).add ((hu.mul hj).div 20 (by decide))))
  have hH := (hA1.add (((hA.mul hA).div 2 (by decide)).mul ((Grade.whole hz.base hx.pos 1 (by decide)).add (((hx.mul hA).mul hk).div 3 (by decide)))))
  have hM := ((hE0.add ((hP.mul hD).div 2 (by decide))).sub (hD.mul hO0))
  have hN := ((((hE1.add ((hE.mul hD).div 2 (by decide))).add ((hP.add (hx.mul hE)).mul hF)).sub (hT.mul hO0)).add (hd.mul (((hB1.mul hO).sub hO1).add ((hB.mul hO).mul hG))))
  have hR := ((hN.add (hA0.mul (hM.add (hx.mul hN)))).add (hH.mul (hP.add (hx.mul (hM.add (hx.mul hN))))))
  have hU := (hx.mul hA)
  exact ⟨hU, hu, hR⟩

def center (z b D T : ℝ) := (evalJet z b D T 0 0 0 0 0).2.2

set_option maxHeartbeats 2000000 in
lemma origin (z b D T e i j k : ℝ) :
    evalJet z b D T 0 e i j k = (0,0,center z b D T) := by
  simp only [center,evalJet,compute,zero_mul,mul_zero,add_zero,zero_add]

def Precise (z b D T x e y tol : ℝ) : Prop :=
  ∀ i j k : ℝ, |i| ≤ 3 → |j| ≤ 3 → |k| ≤ 3 →
    let v := evalJet z b D T x e i j k
    |v.1| ≤ 1 ∧ v.2.1 ≤ 1 ∧ |v.2.2-y| ≤ tol

set_option maxHeartbeats 2000000 in
lemma accurate_pair {z b D T x e c y tol : ℝ}
    (h : Precise z b D T x e y tol) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, |R-y| ≤ tol ∧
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
      evalJet z b D T x e i j k = (x*A,u,R i j k) := by
    simp only [evalJet,compute,fdiv,Nat.cast_ofNat,Nat.cast_one]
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


end
end HeightSwitch.Uniform
