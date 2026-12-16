import Near
namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation Polynomial

variable {K n : ℕ}

def poly (x : Fin K → ℂ) : ℂ[X] :=
  ∑ h, C (x h / (h.val.factorial:ℂ)) * descPochhammer ℂ h.val

theorem poly_deg (x : Fin K → ℂ) (hk : 0 < K) : (poly x).natDegree < K := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hk (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [descPochhammer_natDegree]
  omega

theorem poly_eval (x : Fin K → ℂ) (e : ℕ) :
    (poly x).eval (e:ℂ) = ∑ h, bin e h.val * x h := by
  rw [poly,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,bin]
  have f : (i.val.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i.val
  field_simp

theorem poly_inj (x : Fin K → ℂ) (z : poly x = 0) : x = 0 := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have h := poly_eval x j.val
    rw [z,eval_zero,Finset.sum_eq_single j] at h
    · simpa [bin] using h.symm
    · intro i _ e
      rcases lt_or_gt_of_ne e with r|r
      · rw [ih i r,Pi.zero_apply,mul_zero]
      · simp [bin,Nat.choose_eq_zero_of_lt (show j.val < i.val from r)]
    · simp

abbrev Lines (K : ℕ) := Fin 1900 × Fin (K/920+1)
abbrev Steps (K : ℕ) := Fin 1900 × Fin (K/920)

def start (n j : ℕ) := (n*j+1820)/1821
def arg (n : ℕ) (r : Lines K) := start n r.1.val + r.2.val
def base (s : Steps K) : Lines K := (s.1,s.2.castSucc)
def nextLine (s : Steps K) : Lines K := (s.1,s.2.succ)
def remExp (n : ℕ) (r : Lines K) := 1821 * arg n r - n*r.1.val

theorem arg_step (s : Steps K) (n : ℕ) : arg n (nextLine s) = arg n (base s) + 1 := by
  simp [arg,nextLine,base,add_assoc]

theorem arg_bounds (n : ℕ) (r : Lines K) (hk : 100000 ≤ K) :
    n*r.1.val ≤ 1821*arg n r ∧ 1821*arg n r ≤ n*r.1.val+2*K := by
  unfold arg start
  omega

theorem arg_upper (r : Lines K) (hk : 100000 ≤ K) (hn : n/14 = K) : arg n r ≤ 15*K := by
  have a := (arg_bounds n r hk).2
  have b := Nat.mul_le_mul_left n (show r.1.val ≤ 1900 by omega)
  omega

theorem arg_mono (hk : 100000 ≤ K) (hn : 14*K ≤ n) {r s : Lines K}
    (h : r.1 < s.1) : arg n r < arg n s := by
  have a := (arg_bounds n r hk).2
  have b := (arg_bounds n s hk).1
  have q := Nat.mul_le_mul_left n (show r.1.val+1 ≤ s.1.val from h)
  rw [Nat.mul_add,Nat.mul_one] at q
  omega

theorem arg_inj (hk : 100000 ≤ K) (hn : 14*K ≤ n) :
    Function.Injective (arg (K:=K) n) := by
  intro r s he
  have a : r.1 = s.1 := by
    rcases lt_trichotomy r.1 s.1 with h|h|h
    · exact False.elim ((arg_mono hk hn h).ne he)
    · exact h
    · exact False.elim ((arg_mono hk hn h).ne he.symm)
  unfold arg at he
  rw [a] at he
  exact Prod.ext a (Fin.ext (Nat.add_left_cancel he))

theorem nodes_inj (hk : 100000 ≤ K) (hn : 14*K ≤ n) :
    Function.Injective (fun s : Steps K => (arg n (base s) : ℂ)) := by
  intro r s h
  change (arg n (base r):ℂ) = arg n (base s) at h
  have p := arg_inj hk hn (show arg n (base r) = arg n (base s) by exact_mod_cast h)
  have hh := congrArg Prod.fst p
  have hh2 := congrArg (fun t : Lines K => t.2.val) p
  exact Prod.ext hh (Fin.ext hh2)

theorem many_steps (hk : 100000 ≤ K) : 2*K < Fintype.card (Steps K) := by
  simp only [Steps,Fintype.card_prod,Fintype.card_fin]
  omega


def osc (n : ℕ) (c : GaussianInt) (r : Lines K) : ℂ := A₀^arg n r * twist n c ^ r.1.val

theorem osc_step (n : ℕ) (c : GaussianInt) (s : Steps K) :
    osc n c (nextLine s) = A₀ * osc n c (base s) := by
  rw [osc,osc,arg_step,pow_succ',mul_assoc]
  rfl

theorem osc_ne {c : GaussianInt} (sc : Short n c) (r : Lines K) :
    osc n c r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ a_ne) (pow_ne_zero _ (twist_ne n (norm_short sc)))

def cross (F G : ℂ[X]) : ℂ[X] :=
  taylor 1 F * G - C A₀ * (F * taylor 1 G)

theorem cross_zero {F G : ℂ[X]} (eq : cross F G = 0) : F = 0 ∨ G = 0 := by
  rw [cross,sub_eq_zero] at eq
  have e := congrArg leadingCoeff eq
  simp only [leadingCoeff_mul,leadingCoeff_taylor,leadingCoeff_C] at e
  by_contra! h
  have hm : F.leadingCoeff * G.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr h.1) (leadingCoeff_ne_zero.mpr h.2)
  exact a_one (mul_right_cancel₀ hm (e.symm.trans (one_mul _).symm))

theorem cross_degree {F G : ℂ[X]} (hf : F.natDegree < K) (hg : G.natDegree < K) :
    (cross F G).natDegree ≤ 2*K := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    rw [natDegree_taylor]; omega
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_taylor]; omega

theorem no_relation {F G : ℂ[X]} {c : GaussianInt} (sc : Short n c)
    (hk : 100000 ≤ K) (hn : 14*K ≤ n) (hf : F.natDegree < K) (hg : G.natDegree < K)
    (rel : ∀ r : Lines K, F.eval (arg n r : ℂ) + osc n c r * G.eval (arg n r : ℂ) = 0) :
    F = 0 ∧ G = 0 := by
  have z : cross F G = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) _
      ((cross_degree hf hg).trans_lt (many_steps hk))
    intro s
    rw [cross,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,taylor_eval,taylor_eval]
    have e := rel (nextLine s)
    rw [osc_step,arg_step,Nat.cast_succ] at e
    linear_combination (G.eval (arg n (base s):ℂ)) * e -
      (A₀ * G.eval ((arg n (base s):ℂ)+1)) * rel (base s)
  rcases cross_zero z with f|g
  · refine ⟨f,eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) ?_
      (by have := many_steps hk; omega)⟩
    intro s
    simpa only [f,eval_zero,zero_add,mul_eq_zero,osc_ne sc,false_or] using rel (base s)
  · refine ⟨eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) ?_
      (by have := many_steps hk; omega),g⟩
    intro s
    simpa only [g,eval_zero,mul_zero,add_zero] using rel (base s)


def den (K : ℕ) (c : GaussianInt) := (star J)^(2*K) * c^1900

def numerator (n : ℕ) (c : GaussianInt) (r : Lines K) :=
  J^remExp n r * (star J)^(2*K-remExp n r) * (star c)^r.1.val * c^(1900-r.1.val)

theorem num_id {c : GaussianInt} (sc : Short n c) (hk : 100000 ≤ K) (r : Lines K) :
    ι (numerator n c r) = ι (den K c) * osc n c r := by
  obtain ⟨lo,up⟩ := arg_bounds n r hk
  have hr : remExp n r ≤ 2*K := by unfold remExp; omega
  have he : 1821 * arg n r = remExp n r + n*r.1.val := by unfold remExp; omega
  have ha := alpha_ne
  have hb := pibar_ne
  have hc := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (norm_short sc)
  simp only [numerator,den,osc,twist,A₀,← pow_mul α 1821,he,map_mul,map_pow,
    pow_add α,pow_mul α n,div_pow,mul_pow (ι c)]
  have eq : ι (star J)^(2*K) = ι (star J)^(2*K-remExp n r) * ι (star J)^(remExp n r) := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  have eq' : ι c^1900 = ι c^(1900-r.1.val) * ι c^r.1.val := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [eq,eq']
  field_simp
  rw [α,div_pow]
  field_simp

def integral (n K : ℕ) (c : GaussianInt) : Matrix (Lines K) (Col K) GaussianInt :=
  Matrix.of fun r i => match i with
    | .inl h => ((arg n r).choose h.val : GaussianInt)
    | .inr h => numerator n c r * ((arg n r).choose h.val : GaussianInt)

def grid (n K : ℕ) (c : GaussianInt) : Matrix (Lines K) (Col K) ℂ :=
  Matrix.of fun r i => match i with
    | .inl h => bin (arg n r) h.val
    | .inr h => osc n c r * bin (arg n r) h.val

def scaleCol (c : GaussianInt) : Col K → ℂ := Sum.elim (fun _ => 1) (fun _ => ι (den K c))

theorem integral_scale {c : GaussianInt} (sc : Short n c) (hk : 100000 ≤ K)
    (r : Lines K) (i : Col K) :
    ι (integral n K c r i) = scaleCol c i * grid n K c r i := by
  cases i <;> simp [integral,grid,scaleCol,bin,map_natCast,num_id sc hk,mul_assoc]

theorem grid_inj {c : GaussianInt} (sc : Short n c)
    (hk : 100000 ≤ K) (hn : 14*K ≤ n)
    (x : Col K → ℂ) (hx : (grid n K c).mulVec x = 0) : x = 0 := by
  let a : Fin K → ℂ := fun i => x (.inl i)
  let b : Fin K → ℂ := fun i => x (.inr i)
  have rel : ∀ r : Lines K, (poly a).eval (arg n r : ℂ) +
      osc n c r * (poly b).eval (arg n r : ℂ) = 0 := by
    intro r
    rw [poly_eval,poly_eval,Finset.mul_sum]
    have e := congrFun hx r
    simpa only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,grid,
      Matrix.of_apply,mul_assoc,Pi.zero_apply] using e
  obtain ⟨ha,hb⟩ := no_relation sc hk hn (poly_deg a (by omega)) (poly_deg b (by omega)) rel
  funext j
  cases j with
  | inl i => exact congrFun (poly_inj a ha) i
  | inr i => exact congrFun (poly_inj b hb) i


theorem scale_ne {c : GaussianInt} (sc : Short n c) (i : Col K) :
    scaleCol c i ≠ 0 := by
  cases i with
  | inl => exact one_ne_zero
  | inr =>
    change ι (den K _) ≠ 0
    rw [den,map_mul,map_pow,map_pow]
    exact mul_ne_zero (pow_ne_zero _ pibar_ne)
      (pow_ne_zero _ ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr
        (norm_short sc)))

theorem integral_inj {c : GaussianInt} (sc : Short n c)
    (hk : 100000 ≤ K) (hn : 14*K ≤ n)
    (x : Col K → ℂ) (hx : ((integral n K c).map ι).mulVec x = 0) :
    x = 0 := by
  have a := grid_inj sc hk hn (fun i => scaleCol c i * x i) (by
    funext r
    have e := congrFun hx r
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,integral_scale sc hk] at e
    simp only [Matrix.mulVec,dotProduct]
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    ring)
  funext i
  exact (mul_eq_zero.mp (congrFun a i)).resolve_left (scale_ne sc i)

theorem den_abs (K : ℕ) (c : GaussianInt) :
    ‖ι (den K c)‖ = 17^K * mag c ^ 1900 := by
  rw [den,map_mul,map_pow,map_pow,norm_mul,norm_pow,norm_pow,length_star,pow_mul,norm_pi]
  rfl

theorem lower_grid {c : GaussianInt} (sc : Short n c)
    (hk : 100000 ≤ K) (hn : 14*K ≤ n) :
    ∃ f : Col K ↪ Lines K, 1 ≤ (17^K * mag c ^ 1900)^K *
      ‖((grid n K c).submatrix f id).det‖ := by
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc hk hn)
  refine ⟨f, (mag_lb hf).trans_eq ?_⟩
  have u : ι.mapMatrix ((integral n K c).submatrix f id) =
      Matrix.of (fun i j : Col K =>
        scaleCol c j * ((grid n K c).submatrix f id) i j) := by
    ext i j : 1
    exact integral_scale sc hk _ _
  change ‖ι _‖ = _
  rw [RingHom.map_det,u,Matrix.det_mul_row,Fintype.prod_sum_type]
  simp only [scaleCol,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow]
  rw [den_abs]

end
end OMA.A274721.Near

