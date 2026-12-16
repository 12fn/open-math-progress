import BaF
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

open OMA.A274721.Near (norm_short)

abbrev Steps (Q : ℕ) := Cell × Fin (Q-1)
def base (s : Steps Q) : Rows Q := (s.1,⟨s.2.val,by omega⟩)
def nextLine (s : Steps Q) : Rows Q := (s.1,⟨s.2.val+1,by omega⟩)

theorem arg_step (s : Steps Q) : E (nextLine s) = E (base s) + 1 := by
  simp [E,nextLine,base,Nat.add_assoc]

theorem nodes_inj (Q : ℕ) :
    Function.Injective (fun s : Steps Q => (E (base s) : ℂ)) := by
  intro r s h
  change (E (base r):ℂ) = E (base s) at h
  have p := e_inj (show E (base r) = E (base s) by exact_mod_cast h)
  have a := congrArg Prod.fst p
  have b := congrArg (fun t : Rows Q => t.2.val) p
  exact Prod.ext a (Fin.ext b)

theorem many_steps (hk : K+72=36*Q) : 2*K < Fintype.card (Steps Q) := by
  change 2*K < Fintype.card (Rows (Q-1))
  rw [rows_card]
  omega

def osc (n : ℕ) (c : GaussianInt) (r : Rows Q) : ℂ :=
  A₀^E r * twist n c ^ group r.1

theorem osc_step (n : ℕ) (c : GaussianInt) (s : Steps Q) :
    osc n c (nextLine s) = A₀ * osc n c (base s) := by
  rw [osc,osc,arg_step,pow_succ',mul_assoc]
  rfl

theorem osc_ne {c : GaussianInt} (sc : (J^n*c).im = -1) (r : Rows Q) :
    osc n c r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ a_ne) (pow_ne_zero _ (twist_ne n (norm_short sc)))

theorem no_relation {F G : ℂ[X]} {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : K+72=36*Q) (hf : F.natDegree < K) (hg : G.natDegree < K)
    (rel : ∀ r : Rows Q, F.eval (E r : ℂ) + osc n c r * G.eval (E r : ℂ) = 0) :
    F = 0 ∧ G = 0 := by
  have z : cross F G = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj Q) _
      ((cross_degree hf hg).trans_lt (many_steps hk))
    intro s
    rw [cross,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,taylor_eval,taylor_eval]
    have e := rel (nextLine s)
    rw [osc_step,arg_step,Nat.cast_succ] at e
    linear_combination (G.eval (E (base s):ℂ)) * e -
      (A₀ * G.eval ((E (base s):ℂ)+1)) * rel (base s)
  rcases cross_zero z with f|g
  · refine ⟨f,eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj Q) ?_
      (by have := many_steps hk; omega)⟩
    intro s
    simpa only [f,eval_zero,zero_add,mul_eq_zero,osc_ne sc,false_or] using rel (base s)
  · refine ⟨eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj Q) ?_
      (by have := many_steps hk; omega),g⟩
    intro s
    simpa only [g,eval_zero,mul_zero,add_zero] using rel (base s)



def remExp (r : Rows Q) := 16*(place r.1*Q+r.2.val)
def spanE (Q : ℕ) := 128*Q

theorem arg_form (r : Rows Q) : 16*E r + 32*Q = remExp r + 128*Q*group r.1 := by
  have h := congrArg (fun i => i*Q) (bounds r.1).2.2.2
  unfold E remExp
  linarith

theorem rem_upper (r : Rows Q) : remExp r ≤ spanE Q := by
  unfold remExp spanE
  have h := Nat.mul_le_mul_right Q (show place r.1+1 ≤ 8 from (bounds r.1).2.1)
  rw [Nat.add_mul] at h
  omega

def den (Q : ℕ) (c : GaussianInt) := (J^(32*Q) * (star J)^(96*Q)) * c^12
def numerator (c : GaussianInt) (r : Rows Q) :=
  (-I)^E r * (J^remExp r * (star J)^(spanE Q-remExp r) *
    (star c)^group r.1 * c^(12-group r.1))

theorem num_id {c : GaussianInt} (sc : (J^n*c).im = -1) (hn : n=128*Q) (r : Rows Q) :
    ι (numerator c r) = ι (den Q c) * osc n c r := by
  have hr := rem_upper r
  have he : 16*E r + 32*Q = remExp r + n*group r.1 := by rw [hn,arg_form]
  have ha := alpha_ne
  have hb := pibar_ne
  have hc := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (norm_short sc)
  have hd : ι (J^(32*Q) * (star J)^(96*Q)) = ι (star J)^(spanE Q) * α^(32*Q) := by
    rw [map_mul,map_pow,map_pow,α,div_pow,
      show spanE Q = 96*Q+32*Q by unfold spanE;omega,pow_add]
    field_simp
  rw [den,map_mul,hd]
  simp only [numerator,osc,twist,A₀,mul_pow (-Complex.I),map_neg,map_I,
    ← pow_mul α 16,map_mul,map_pow,div_pow,mul_pow (ι c)]
  have eq : ι (star J)^(spanE Q) = ι (star J)^(spanE Q-remExp r) * ι (star J)^(remExp r) := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  have eq' : ι c^12 = ι c^(12-group r.1) * ι c^group r.1 := by
    rw [← pow_add,Nat.sub_add_cancel (bounds r.1).1.le]
  have key : α^(16*E r) * α^(32*Q) = α^(remExp r) * (α^n)^group r.1 := by
    rw [← pow_add,he,pow_add,pow_mul α n]
  have t : ι J ^ remExp r = α^(remExp r) * ι (star J)^remExp r := by
    rw [α,div_pow]; field_simp
  rw [eq,eq',t]
  field_simp
  linear_combination -(ι (star c)^group r.1) * key

end
end OMA.A274721.Bands
