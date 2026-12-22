import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Growth
open Matrix

def characteristic (k z : ℂ) : ℂ :=
  (!![z+3+k,0,-3,-3; -k,z,0,-3; -4,0,z+2,0; -4,-4,0,z+5] :
   Matrix (Fin 4) (Fin 4) ℂ).det

def poly {R : Type} [CommRing R] (k z : R) :=
  z^4+(10+k)*z^3+(7*k-5)*z^2-(114+14*k)*z+72-48*k

lemma expand (k z : ℂ) : characteristic k z = poly k z := by
  unfold characteristic poly
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three, submatrix_apply]
  simp [Matrix.cons_val, Fin.succAbove]
  ring

def D (k a z : ℂ) := z^3+a*z^2+a^2*z+a^3+(10+k)*(z^2+a*z+a^2)+(7*k-5)*(z+a)-(114+14*k)
def E (k a b z : ℂ) := z^2+b*z+b^2+a*(z+b)+a^2+(10+k)*(z+b+a)+(7*k-5)
lemma exhaust {k a b c d z : ℂ} (ab : b ≠ a) (ac : c ≠ a) (ad : d ≠ a)
    (bc : c ≠ b) (bd : d ≠ b) (cd : d ≠ c)
    (ha : poly k a = 0) (hb : poly k b = 0) (hc : poly k c = 0)
    (hd : poly k d = 0) (hz : poly k z = 0) :
    z = a ∨ z = b ∨ z = c ∨ z = d := by
  have h1 (x : ℂ) (hx : poly k x = 0) (ne : x ≠ a) : D k a x = 0 := by
    apply (mul_eq_zero.mp (show (x-a)*D k a x = 0 by
      calc
        _ = poly k x - poly k a := by unfold poly D; ring
        _ = 0 := by rw [hx,ha,sub_self])).resolve_left (sub_ne_zero.mpr ne)
  have h2 (x : ℂ) (hx : poly k x = 0) (na : x ≠ a) (nb : x ≠ b) : E k a b x = 0 := by
    apply (mul_eq_zero.mp (show (x-b)*E k a b x = 0 by
      calc
        _ = D k a x - D k a b := by unfold D E; ring
        _ = 0 := by rw [h1 x hx na,h1 b hb ab,sub_self])).resolve_left (sub_ne_zero.mpr nb)
  have h3 (x : ℂ) (hx : poly k x = 0) (na : x ≠ a) (nb : x ≠ b) (nc : x ≠ c) :
      x+c+b+a+(10+k) = 0 := by
    apply (mul_eq_zero.mp (show (x-c)*(x+c+b+a+(10+k)) = 0 by
      calc
        _ = E k a b x - E k a b c := by unfold E; ring
        _ = 0 := by rw [h2 x hx na nb,h2 c hc ac bc,sub_self])).resolve_left (sub_ne_zero.mpr nc)
  by_cases za : z = a
  · exact Or.inl za
  by_cases zb : z = b
  · exact Or.inr (Or.inl zb)
  by_cases zc : z = c
  · exact Or.inr (Or.inr (Or.inl zc))
  right; right; right
  exact add_right_cancel (add_right_cancel (add_right_cancel (add_right_cancel
    ((h3 z hz za zb zc).trans (h3 d hd ad bd cd).symm))))

def Bound (k t : ℝ) := IsGreatest {r : ℝ | ∃ z : ℂ, characteristic k z = 0 ∧ z.re = r} t

lemma castroot {k x : ℝ} (h : poly k x = 0) : poly (k : ℂ) (x : ℂ) = 0 := by
  unfold poly at *
  exact_mod_cast h

lemma bracket (k l u : ℝ) (lu : l ≤ u) (lo : 1 < l)
    (h0 : 0 ≤ poly k (-10)) (h1 : poly k (-9) ≤ 0)
    (h2 : poly k (-5) ≤ 0) (h3 : 0 ≤ poly k (-4))
    (h4 : 0 ≤ poly k 0) (h5 : poly k 1 ≤ 0)
    (h6 : poly k l ≤ 0) (h7 : 0 ≤ poly k u) :
    ∃ t ∈ Set.Icc l u, Bound k t := by
  have cont : Continuous (poly k) := by unfold poly; fun_prop
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc' (show (-10:ℝ) ≤ -9 by norm_num)
    cont.continuousOn (show 0 ∈ Set.Icc _ _ from ⟨h1,h0⟩)
  obtain ⟨b,hb,eb⟩ := intermediate_value_Icc (show (-5:ℝ) ≤ -4 by norm_num)
    cont.continuousOn (show 0 ∈ Set.Icc _ _ from ⟨h2,h3⟩)
  obtain ⟨c,hc,ec⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    cont.continuousOn (show 0 ∈ Set.Icc _ _ from ⟨h5,h4⟩)
  obtain ⟨d,hd,ed⟩ := intermediate_value_Icc lu cont.continuousOn
    (show 0 ∈ Set.Icc _ _ from ⟨h6,h7⟩)
  refine ⟨d,hd,⟨d, (expand _ _).trans (castroot ed),Complex.ofReal_re d⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [expand] at hz
  have ab : a < b := by linarith [ha.2,hb.1]
  have bc : b < c := by linarith [hb.2,hc.1]
  have cd : c < d := by linarith [hc.2,hd.1]
  have ne {x y : ℝ} (h : x < y) : (y : ℂ) ≠ x := fun e => h.ne' (Complex.ofReal_injective e)
  rcases exhaust (ne ab) (ne (ab.trans bc)) (ne (ab.trans (bc.trans cd))) (ne bc)
    (ne (bc.trans cd)) (ne cd) (castroot ea) (castroot eb) (castroot ec) (castroot ed) hz
    with rfl|rfl|rfl|rfl <;> simp only [Complex.ofReal_re] <;> linarith

theorem reversal : ∃ s t : ℝ, Bound 0 s ∧ Bound 1 t ∧ s < t := by
  obtain ⟨s,hs,bs⟩ := bracket 0 (282/100) (283/100) (by norm_num) (by norm_num)
    (by norm_num [poly]) (by norm_num [poly]) (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly]) (by norm_num [poly]) (by norm_num [poly])
  obtain ⟨t,ht,bt⟩ := bracket 1 (286/100) (287/100) (by norm_num) (by norm_num)
    (by norm_num [poly]) (by norm_num [poly]) (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly]) (by norm_num [poly]) (by norm_num [poly])
  exact ⟨s,t,bs,bt,by linarith [hs.2,ht.1]⟩

def Lk (k : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![-8-k,0,3,3; k,-4,0,3; 4,0,-3,0; 4,4,0,-6]
/-- referee: `characteristic` is det(z I - (L(k)+diag(5,4,1,1))) -/
theorem char_is_model (k z : ℂ) :
    characteristic k z = (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (Lk k + !![5,0,0,0;0,4,0,0;0,0,1,0;0,0,0,1])).det := by
  unfold characteristic; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lk,Matrix.cons_val] <;> ring
#print axioms char_is_model

end Growth
