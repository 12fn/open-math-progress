import bivar
import vdm
namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid
open scoped Polynomial.Bivariate
noncomputable section
variable {f g : ℚ[X][Y]}

theorem degX_iff {A : ℕ} : degX f ≤ A ↔ ∀ i, (f.coeff i).natDegree ≤ A := by
  refine ⟨fun h i => (degX_coeff _ _).trans h,fun h => ?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro i
  rw [coeff_swap,coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hj)

theorem swap_eval (x y : ℚ) (f : ℚ[X][Y]) :
    (Bivariate.swap f).evalEval x y = f.evalEval y x := by
  rw [← coe_aevalAeval_eq_evalEval,Bivariate.aevalAeval_swap,coe_aevalAeval_eq_evalEval]

theorem taylor_eval₂ (u : ℚ[X]) (x y : ℚ) (f : ℚ[X][Y]) :
    (taylor u f).evalEval x y = f.evalEval x (y+u.eval x) := by
  rw [← eval₂_evalRingHom]
  exact TranslateDet.eval_shift (evalRingHom x) _ _ _

theorem degX_taylor (f : ℚ[X][Y]) (u : ℚ[X]) :
    degX (taylor u f) ≤ degX f + f.natDegree * u.natDegree := by
  unfold degX
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  rw [map_sum,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [taylor_mul,taylor_C,taylor_X_pow,map_mul,Bivariate.swap_C,map_pow,map_add,
    Bivariate.swap_Y,Bivariate.swap_C]
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  · exact natDegree_map_le.trans (degX_coeff f i)
  rw [natDegree_pow]
  apply Nat.mul_le_mul hi'
  apply (natDegree_add_le _ _).trans
  exact max_le (by simp) natDegree_map_le

def tx (a : ℚ[X]) (f : ℚ[X][Y]) := Bivariate.swap (taylor a (Bivariate.swap f))

theorem tx_eval (x y : ℚ) (a : ℚ[X]) (f : ℚ[X][Y]) :
    (tx a f).evalEval x y = f.evalEval (x+a.eval y) y := by
  rw [tx,swap_eval,taylor_eval₂,swap_eval]

theorem tx_X (a : ℚ[X]) (f : ℚ[X][Y]) : degX (tx a f) = degX f := by
  rw [tx,degX,Bivariate.swap_swap_apply,natDegree_taylor]; rfl

theorem tx_Y (a : ℚ[X]) (f : ℚ[X][Y]) :
    (tx a f).natDegree ≤ f.natDegree + degX f * a.natDegree := by
  have h := degX_taylor (Bivariate.swap f) a
  unfold degX at h
  rw [Bivariate.swap_swap_apply] at h
  exact h

def move (a b : ℚ) (f : ℚ[X][Y]) := taylor (C b) (tx (C a) f)

theorem move_eval (x y a b : ℚ) (f : ℚ[X][Y]) :
    (move a b f).evalEval x y = f.evalEval (x+a) (y+b) := by
  rw [move,taylor_eval₂,tx_eval,eval_C,eval_C]

theorem move_X (a b : ℚ) (f : ℚ[X][Y]) : degX (move a b f) ≤ degX f := by
  apply (degX_taylor _ _).trans
  rw [natDegree_C,tx_X,mul_zero,add_zero]

theorem move_Y (a b : ℚ) (f : ℚ[X][Y]) : (move a b f).natDegree ≤ f.natDegree := by
  rw [move,natDegree_taylor]
  simpa using tx_Y (C a) f



theorem line_eval (u w : ℚ[X]) (f : ℚ[X][Y]) (t : ℚ) :
    (f.aevalAeval u w).eval t = f.evalEval (u.eval t) (w.eval t) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,eval_add,hf,hg,evalEval_add]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aevalAeval_C,aevalAeval_Y,
      eval_mul,eval_pow,evalEval_mul,evalEval_pow,evalEval_C,evalEval_X]
    rw [aeval_def,algebraMap_eq,← comp,eval_comp]

theorem line_zero {a b x y : ℚ} (hd : f ∣ move a b f) (he : f.evalEval x y = 0) (t : ℚ) :
    f.evalEval (x+t*a) (y+t*b) = 0 := by
  have hu (i : ℕ) : f.evalEval (x+i*a) (y+i*b) = 0 := by
    induction i with
    | zero => simpa using he
    | succ i ih =>
      have h := evalEval_dvd (x+i*a) (y+i*b) hd
      rw [ih,zero_dvd_iff,move_eval] at h
      push_cast
      rw [add_mul,add_mul,one_mul,one_mul,← add_assoc,← add_assoc]
      exact h
  let g := f.aevalAeval (C x + X*C a) (C y + X*C b)
  have hg (r : ℚ) : g.eval r = f.evalEval (x+r*a) (y+r*b) := by
    simp only [g,line_eval,eval_add,eval_mul,eval_C,eval_X]
  have hz : g = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨i,rfl⟩
    exact (hg i).trans (hu i)
  rw [← hg,hz,eval_zero]

theorem section_ne (hf : f ≠ 0) :
    ∃ x : ℚ, f.map (evalRingHom x) ≠ 0 := by
  by_contra! h
  apply hf
  apply Polynomial.ext
  intro i
  apply Polynomial.funext
  intro x
  have he := congrArg (fun g : ℚ[X] => g.coeff i) (h x)
  simp only [coeff_map,coe_evalRingHom,coeff_zero] at he
  rw [coeff_zero,eval_zero]
  exact he


theorem move_degree (a b : ℚ) (f : ℚ[X][Y]) :
    (resultant f (move a b f)).natDegree ≤ 2 * degX f * f.natDegree := by
  let g := move a b f
  have hentry : ∀ i j, ((sylvester f g f.natDegree g.natDegree) i j).natDegree ≤ degX f := by
    intro i j
    induction j using Fin.addCases
    · rw [sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact (degX_coeff g _).trans (move_X a b f)
      · simp
    · rw [sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact degX_coeff _ _
      · simp
  rw [resultant,Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (sum_le_sum (fun i _ => hentry (σ i) i)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  nlinarith only [Nat.mul_le_mul_right (degX f) (move_Y a b f)]


theorem move_nonzero (a b : ℚ) (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    (hnd : ¬ f ∣ move a b f) : resultant f (move a b f) ≠ 0 := by
  let K := FractionRing ℚ[X]
  let φ := algebraMap ℚ[X] K
  have hφ := IsFractionRing.injective ℚ[X] K
  have hp := hf.isPrimitive hdeg
  have hir : Irreducible (f.map φ) :=
    (hp.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have hc : IsCoprime (f.map φ) ((move a b f).map φ) :=
    hir.coprime_iff_not_dvd.mpr (mt (hp.dvd_iff_fraction_map_dvd_fraction_map K).mpr hnd)
  have h := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hφ,natDegree_map_eq_of_injective hφ,resultant_map_map] at h
  exact fun e => h (by rw [e,map_zero])


theorem move_root {x y a b : ℚ} {f : ℚ[X][Y]} (hdeg : f.natDegree ≠ 0)
    (hf : f.evalEval x y = 0) (hg : f.evalEval (x+a) (y+b) = 0) :
    (resultant f (move a b f)).IsRoot x := by
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant f (move a b f)
    le_rfl le_rfl (Or.inl hdeg)
  have h := congrArg (evalEval x y) he
  rw [evalEval_add,evalEval_mul,evalEval_mul,move_eval,hf,hg,evalEval_C,zero_mul,
    zero_mul,zero_add] at h
  exact h.symm



end
end PrimeCollision.Plane

