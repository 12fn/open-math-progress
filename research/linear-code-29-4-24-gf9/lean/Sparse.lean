import Local
noncomputable section
open Finset Polynomial
set_option linter.unusedSectionVars false
namespace Nine

def six {R : Type} [CommRing R] (A B C D E F x y z t : R) :=
  A*x^2*y^2 + B*x^2*z^2 + C*x^2*t^2 + D*y^2*z^2 + E*y^2*t^2 + F*z^2*t^2

variable {K : Type} [Field K] [Fintype K] [CharP K 3] (q : Fintype.card K = 9)
include q

-- Extend across zeros of the prefactor along an affine line.
set_option maxHeartbeats 1200000 in
lemma cancel_four (A B C' D E F : K) (x y z t : K[X])
    (nz : (x*y*z*t).eval 0 ≠ 0)
    (dx : x.natDegree ≤ 1) (dy : y.natDegree ≤ 1)
    (dz : z.natDegree ≤ 1) (dt : t.natDegree ≤ 1)
    (van : ∀ r, x.eval r*y.eval r*z.eval r*t.eval r*
       six A B C' D E F (x.eval r) (y.eval r) (z.eval r) (t.eval r) = 0) :
    six A B C' D E F (x.eval 1) (y.eval 1) (z.eval 1) (t.eval 1) = 0 := by
  let P := six (C A) (C B) (C C') (C D) (C E) (C F) x y z t
  have step (a : K) (u v : K[X]) (du : u.natDegree ≤ 1) (dv : v.natDegree ≤ 1) :
      (C a * u^2 * v^2).natDegree ≤ 4 := by
    have p := natDegree_pow_le (p:=u) (n:=2)
    have r := natDegree_pow_le (p:=v) (n:=2)
    exact natDegree_mul_le.trans (by have := natDegree_C_mul_le a (u^2); omega)
  have dp : P.natDegree ≤ 4 := by
    unfold P six
    have h1 := natDegree_add_le_of_degree_le (step A x y dx dy) (step B x z dx dz)
    have h2 := natDegree_add_le_of_degree_le h1 (step C' x t dx dt)
    have h3 := natDegree_add_le_of_degree_le h2 (step D y z dy dz)
    have h4 := natDegree_add_le_of_degree_le h3 (step E y t dy dt)
    exact natDegree_add_le_of_degree_le h4 (step F z t dz dt)
  have e : x*y*z*t*P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ univ
    · intro r _
      simpa only [P,six,eval_mul,eval_add,eval_C,eval_pow] using van r
    · rw [card_univ,q]
      have h1 := natDegree_mul_le (p:=x) (q:=y)
      have h2 := natDegree_mul_le (p:=x*y) (q:=z)
      have h3 := natDegree_mul_le (p:=x*y*z) (q:=t)
      have h4 := natDegree_mul_le (p:=x*y*z*t) (q:=P)
      omega
  have h : P = 0 := (mul_eq_zero.mp e).resolve_left (fun m => nz (by rw [m,eval_zero]))
  have hh : P.eval 1 = 0 := by rw [h,eval_zero]
  simpa only [P,six,eval_mul,eval_add,eval_C,eval_pow] using hh

lemma coeff_vanish (A B C' D E F a b c : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (van : ∀ x y z t, x = a*y+b*z+c*t → x*y*z*t*six A B C' D E F x y z t = 0) :
    ∀ x y z t, six A B C' D E F x y z t = 0 := by
  obtain ⟨r,hr,hx⟩ : ∃ r : K, r ≠ 0 ∧ a*r+b+c ≠ 0 := by
    by_cases h : a*1+b+c = 0
    · refine ⟨-1,by simp,fun e => ?_⟩
      have d : (2:K) ≠ 0 := by
        intro h2
        exact different (K:=K) (by linear_combination h2)
      exact mul_ne_zero d ha (by linear_combination h-e)
    exact ⟨1,one_ne_zero,h⟩
  have eq (y z t : K) : six A B C' D E F (a*y+b*z+c*t) y z t = 0 := by
    let L (u v : K) := C u + C (v-u)*X
    let Q := C a * L r y + C b * L 1 z + C c * L 1 t
    have dl (u v : K) : (L u v).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
    have dq : Q.natDegree ≤ 1 := by
      unfold Q
      exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        ((natDegree_C_mul_le a _).trans (dl r y)) ((natDegree_C_mul_le b _).trans (dl 1 z)))
        ((natDegree_C_mul_le c _).trans (dl 1 t))
    have he := cancel_four q A B C' D E F Q (L r y) (L 1 z) (L 1 t)
      (by simp [Q,L,hr,hx]) dq (dl _ _) (dl _ _) (dl _ _)
      (fun k => van _ _ _ _ (by simp [Q]))
    simpa [Q,L] using he
  have hA : A = 0 := by simpa [six,ha] using eq 1 0 0
  have hB : B = 0 := by simpa [six,hb] using eq 0 1 0
  have hD : D = 0 := by simpa [six,hA,hB] using eq 1 1 0
  subst A; subst B; subst D
  have hC : C' = 0 := by
    by_contra h
    have d : (2:K) ≠ 0 := by
      intro h2
      exact different (K:=K) (by linear_combination h2)
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero d ha) hb) h
    unfold six at eq
    linear_combination eq 1 1 1 - eq 1 0 1 - eq 0 1 1 + eq 0 0 1
  subst C'
  have hE : E = 0 := by simpa [six] using eq 1 0 1
  have hF : F = 0 := by simpa [six] using eq 0 1 1
  simp [six,hE,hF]
end Nine
