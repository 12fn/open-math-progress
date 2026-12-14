import Inter

namespace OMA.A274721.Interpolation
noncomputable section
open Polynomial ComplexConjugate


abbrev ι := GaussianInt.toComplex
def q : GaussianInt[X] := X^2 - (C I * X + 1)
def α : ℂ := ι J / ι (star J)
def zeta (u : ℂ) : ℂ := (u + Complex.I)/2

theorem q_monic : q.Monic := by
  unfold q
  apply monic_X_pow_sub
  compute_degree!

theorem q_deg : q.natDegree = 2 := by
  unfold q
  compute_degree!

theorem pi_star : J * star J = 17 := by decide

theorem pi_ne : ι J ≠ 0 := by
  apply (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr
  decide

theorem pibar_ne : ι (star J) ≠ 0 := by
  apply (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr
  decide

theorem alpha_ne : α ≠ 0 := div_ne_zero pi_ne pibar_ne

theorem map_I : ι I = Complex.I := by
  change ((I : GaussianInt) : ℂ) = _
  simp [GaussianInt.toComplex_def,I]

theorem map_q : q.map ι = X^2 - (C Complex.I * X + 1) := by
  simp [q,map_I]

theorem roots_zeta {u : ℂ} (h : u^2 = 3) :
    (X-C (zeta u)) ∣ q.map ι := by
  rw [dvd_iff_isRoot,IsRoot.def,map_q]
  simp only [eval_sub,eval_pow,eval_X,eval_add,eval_mul,eval_C,eval_one,zeta]
  linear_combination h / 4 - Complex.I_sq / 4

theorem q_alpha : ι (star J)^2 * (q.map ι).eval α = -Complex.I := by
  rw [map_q]
  simp only [eval_sub,eval_pow,eval_X,eval_add,eval_mul,eval_C,eval_one,α]
  have he : J^2 - (I * J * star J + star J ^2) = -I := by decide
  have eh := congrArg ι he
  simp only [map_sub,map_pow,map_add,map_mul,map_neg,map_I] at eh
  rw [← eh]
  have := pibar_ne
  field_simp


theorem zeta_ne {u : ℂ} (h : u^2 = 3) : zeta u ≠ 0 := by
  intro e
  have t := roots_zeta h
  rw [e,dvd_iff_isRoot,IsRoot.def,map_q] at t
  simp at t

theorem zeta_ne_alpha {u : ℂ} (h : u^2 = 3) : zeta u ≠ α := by
  intro e
  have t := roots_zeta h
  rw [e,dvd_iff_isRoot,IsRoot.def] at t
  have m := q_alpha
  rw [t,mul_zero,eq_comm,neg_eq_zero] at m
  exact Complex.I_ne_zero m

theorem inject_q {n l K D : ℕ} {c : ℂ} {F G : ℂ[X]}
    (hc : c ≠ 0) (hl : l ≤ n) (hf : F.natDegree < l) (hg : G.natDegree < l)
    (hk : 0 < K) (hd : 0 < D) (hcount : 2*l+2 ≤ 2*K+D)
    (hq : (q.map ι)^K ∣ F + X^n * G)
    (ha : (X-C α)^D ∣ F + C c * X^n * G) :
    F = 0 ∧ G = 0 := by
  let u : ℂ := ↑(Real.sqrt 3)
  have hu : u^2 = 3 := by
    unfold u
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hv : (-u)^2 = 3 := by rw [neg_sq,hu]
  have ne : zeta u ≠ zeta (-u) := by
    intro e
    have t : u = 0 := by unfold zeta at e; linear_combination e
    rw [t] at hu
    norm_num at hu
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply interpolation ne (zeta_ne_alpha hu) (zeta_ne_alpha hv) (zeta_ne hu)
    (zeta_ne hv) alpha_ne hc hl hf hg (k:=k) (j:=j) (by omega) _ _ ha
  · simpa only [map_one,one_mul] using (pow_dvd_pow_of_dvd (roots_zeta hu) (k+1)).trans hq
  · simpa only [map_one,one_mul] using (pow_dvd_pow_of_dvd (roots_zeta hv) (k+1)).trans hq

variable {l : ℕ}

def block (v : Fin l → ℂ) : ℂ[X] := ∑ i : Fin l, C (v i) * X^i.val

theorem block_deg (v : Fin l → ℂ) (hl : 0 < l) : (block v).natDegree < l := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hl (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  omega

theorem block_coeff (v : Fin l → ℂ) (j : Fin l) : (block v).coeff j.val = v j := by
  simp only [block,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj]
  simp


theorem minor_exists {m r : Type} [Fintype m] [DecidableEq m] [Fintype r]
    (A : Matrix r m GaussianInt)
    (hi : ∀ v, (A.map ι).mulVec v = 0 → v = 0) :
    ∃ f : m ↪ r, (A.submatrix f id).det ≠ 0 := by
  classical
  let B := A.map ι
  have inj : Function.Injective B.mulVec := by
    intro x y h
    apply sub_eq_zero.mp
    apply hi
    rw [Matrix.mulVec_sub,show (A.map ι).mulVec x = _ from h,sub_self]
  obtain ⟨κ,a,ha,H,li⟩ := exists_linearIndependent' ℂ B.row
  let := Fintype.ofInjective a ha
  have cc : Fintype.card m = Fintype.card κ := by
    rw [← finrank_span_eq_card li,H,← Matrix.rank_eq_finrank_span_row,
      Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card (Matrix.mulVec_injective_iff.mp inj)]
  let f := Fintype.equivOfCardEq cc
  let g : m ↪ r := ⟨a ∘ f,ha.comp f.injective⟩
  have t : IsUnit (B.submatrix g id) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (li.comp f f.injective)
  have b := (Matrix.isUnit_iff_isUnit_det _).mp t
  refine ⟨g,fun z => b.ne_zero ?_⟩
  have e := congrArg ι z
  rw [RingHom.map_det,map_zero] at e
  exact e

def remq (k e : ℕ) : GaussianInt[X] := X^e %ₘ q^k

theorem remq_deg {k : ℕ} (hk : 0 < k) (e : ℕ) :
    (remq k e).natDegree < 2*k := by
  have d : (q^k).natDegree = 2*k := by rw [natDegree_pow,q_deg,mul_comm]
  have ne : q^k ≠ 1 := by
    intro h
    rw [h,natDegree_one] at d
    omega
  rw [← d]
  exact natDegree_modByMonic_lt _ (q_monic.pow k) ne

theorem remq_sub (k e : ℕ) :
    (q.map ι)^k ∣ X^e - (remq k e).map ι := by
  rw [remq,modByMonic_eq_sub_mul_div]
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_mul,
    sub_sub_cancel]
  exact dvd_mul_right _ _


def remBlock (k b : ℕ) (v : Fin l → ℂ) : ℂ[X] :=
  ∑ i, C (v i) * (remq k (b+i.val)).map ι

theorem remBlock_dvd (k b : ℕ) (v : Fin l → ℂ) :
    (q.map ι)^k ∣ X^b * block v - remBlock k b v := by
  unfold block remBlock
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [mul_left_comm,← mul_sub,← pow_add]
  exact dvd_mul_of_dvd_right (remq_sub _ _) _

theorem remBlock_coeff (k b h : ℕ) (v : Fin l → ℂ) :
    (remBlock k b v).coeff h = ∑ i, ι ((remq k (b+i.val)).coeff h) * v i := by
  simp only [remBlock,finsetSum_coeff,coeff_C_mul,coeff_map]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem remBlock_high {k h : ℕ} (hk : 0 < k) (hh : 2*k ≤ h)
    (b : ℕ) (v : Fin l → ℂ) : (remBlock k b v).coeff h = 0 := by
  rw [remBlock_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_eq_zero_of_natDegree_lt ((remq_deg hk _).trans_le hh),map_zero,zero_mul]

theorem blocks_dvd {k : ℕ} (hk : 0 < k) (n : ℕ) (f g : Fin l → ℂ)
    (h : ∀ j : Fin (2*k), (remBlock k 0 f).coeff j + (remBlock k n g).coeff j = 0) :
    (q.map ι)^k ∣ block f + X^n * block g := by
  have e : remBlock k 0 f + remBlock k n g = 0 := by
    ext j
    rw [coeff_add,coeff_zero]
    by_cases hj : j < 2*k
    · exact h ⟨j,hj⟩
    · rw [remBlock_high hk (le_of_not_gt hj),remBlock_high hk (le_of_not_gt hj),add_zero]
  have d := dvd_add (remBlock_dvd k 0 f) (remBlock_dvd k n g)
  rwa [pow_zero,one_mul,sub_add_sub_comm,e,sub_zero] at d

def jet (l b : ℕ) (c : GaussianInt) (h i : ℕ) : GaussianInt :=
  J^i * star J^(l-1-i) * c * ((b+i).choose h : GaussianInt)

theorem jet_id (b : ℕ) (c : GaussianInt) (h : ℕ) (i : Fin l) :
    ι (jet l b c h i.val) * α^b =
    ι (star J)^(l-1) * ι c * α^h * (taylor α (X^(b+i.val))).coeff h := by
  rw [jet,taylor_X_pow,coeff_X_add_C_pow]
  simp only [map_mul,map_pow,map_natCast]
  by_cases he : h ≤ b+i.val
  · have e : α^h * α^(b+i.val-h) = α^(b+i.val) := by rw [← pow_add,Nat.add_sub_of_le he]
    have hm : ι J^i.val * ι (star J)^(l-1-i.val) = ι (star J)^(l-1) * α^i.val := by
      have t : ι (star J)^(l-1) = ι (star J)^(l-1-i.val) * ι (star J)^i.val := by
        rw [← pow_add,Nat.sub_add_cancel (by omega)]
      have := pibar_ne
      rw [t,α,div_pow]
      field_simp
    rw [hm]
    rw [pow_add] at e
    linear_combination -(ι (star J)^(l-1) * ι c * ((b+i.val).choose h : ℂ)) * e
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge he)]


theorem jet_sum (b : ℕ) (c : GaussianInt) (h : ℕ) (v : Fin l → ℂ) :
    (∑ i, ι (jet l b c h i.val) * v i) * α^b =
    ι (star J)^(l-1) * ι c * α^h * (taylor α (X^b * block v)).coeff h := by
  unfold block
  rw [Finset.mul_sum,map_sum,finsetSum_coeff,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm,jet_id,mul_left_comm (X^b),← pow_add,
    taylor_mul,taylor_C,coeff_C_mul]
  ring

def twist (n : ℕ) (c : GaussianInt) : ℂ := ι (star c) / (ι c * α^n)

theorem twist_ne (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) : twist n c ≠ 0 := by
  have hinj : ∀ {x}, ι x ≠ 0 ↔ x ≠ 0 := fun {_} => map_ne_zero_iff ι GaussianInt.toComplex_injective
  exact div_ne_zero (hinj.mpr (star_ne_zero.mpr hc))
    (mul_ne_zero (hinj.mpr hc) (pow_ne_zero _ alpha_ne))

theorem jets_dvd {n D : ℕ} {c : GaussianInt} (hc : c ≠ 0) (f g : Fin l → ℂ)
    (hj : ∀ h : Fin D, (∑ i, ι (jet l 0 c h i.val) * f i) +
      (∑ i, ι (jet l n (star c) h i.val) * g i) = 0) :
    (X-C α)^D ∣ block f + C (twist n c) * X^n * block g := by
  have tc : ι c * α^n * twist n c = ι (star c) := by
    apply mul_div_cancel₀
    exact mul_ne_zero ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr hc)
      (pow_ne_zero _ alpha_ne)
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro h hh
  rw [map_add,mul_assoc,taylor_mul,taylor_C,coeff_add,coeff_C_mul]
  have a := jet_sum 0 c h f
  rw [pow_zero,mul_one,pow_zero,one_mul] at a
  have b := jet_sum n (star c) h g
  have e := congrArg (· * α^n) (hj ⟨h,hh⟩)
  change ((_ + _) * α^n) = 0 * α^n at e
  simp only [add_mul,a,b,zero_mul] at e
  rw [← tc] at e
  have h1 : ι c ≠ 0 := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr hc
  have h2 := pibar_ne
  have h3 := alpha_ne
  apply mul_left_cancel₀ (show ι (star J)^(l-1) * ι c * α^h * α^n ≠ 0 by positivity)
  rw [mul_zero]
  linear_combination e

abbrev Col (l : ℕ) := Fin l ⊕ Fin l
abbrev Row (k D : ℕ) := Fin (2*k) ⊕ Fin D

def mat (n l k D : ℕ) (c : GaussianInt) : Matrix (Row k D) (Col l) GaussianInt :=
  Matrix.of fun r i => match r,i with
    | .inl h,.inl j => (remq k (0+j.val)).coeff h.val
    | .inl h,.inr j => (remq k (n+j.val)).coeff h.val
    | .inr h,.inl j => jet l 0 c h.val j.val
    | .inr h,.inr j => jet l n (star c) h.val j.val


theorem mat_inj {n k D : ℕ} {c : GaussianInt} (hc : c ≠ 0)
    (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2*l+2 ≤ 2*k+D)
    (v : Col l → ℂ) (hv : ((mat n l k D c).map ι).mulVec v = 0) : v = 0 := by
  let f : Fin l → ℂ := fun i => v (.inl i)
  let g : Fin l → ℂ := fun i => v (.inr i)
  have hq := blocks_dvd hk n f g (by
    intro j
    rw [remBlock_coeff,remBlock_coeff]
    have e := congrFun hv (.inl j)
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.zero_apply] at e
    exact e)
  have ha : (X-C α)^D ∣ block f + C (twist n c) * X^n * block g := by
    apply jets_dvd hc
    intro j
    have e := congrFun hv (.inr j)
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.zero_apply] at e
    exact e
  obtain ⟨hf,hg⟩ := inject_q (twist_ne n hc) hln (block_deg f hl) (block_deg g hl)
    hk hd hc' hq ha
  funext i
  cases i with
  | inl j => change f j = 0; rw [← block_coeff f j,hf,coeff_zero]
  | inr j => change g j = 0; rw [← block_coeff g j,hg,coeff_zero]

def idx : Col l → ℕ := Sum.elim Fin.val Fin.val

theorem deficit_sum (l d : ℕ) (hd : d ≤ l) :
    (∑ i : Col l, (d - idx i)) = d*(d+1) := by
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin l, (d - i.val)) + (∑ i : Fin l, (d - i.val)) = _
  rw [Fin.sum_univ_eq_sum_range]
  have e : ∑ i ∈ Finset.range l, (d-i) = ∑ i ∈ Finset.range d, (d-i) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hd)
    intro i _ hi
    simp only [Finset.mem_range] at hi
    omega
  rw [e]
  have h : ∑ i ∈ Finset.range d, (d-i) = ∑ i ∈ Finset.range d, (i+1) := by
    rw [← Finset.sum_range_reflect (fun i => i+1) d]
    exact Finset.sum_congr rfl (fun i hi => by simp only [Finset.mem_range] at hi; omega)
  rw [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  have p := Finset.sum_range_id_mul_two d
  rw [Nat.mul_sub, Nat.mul_one] at p
  rw [Nat.mul_add, Nat.mul_one]
  have hsq := Nat.le_mul_self d
  omega


def fee (t : ℕ) := t * (t/2) - t/2*(t/2+1)

theorem exponent_bound (s : Finset (Col l)) (σ : Equiv.Perm (Col l)) :
    fee s.card ≤ ∑ i ∈ s, idx (σ i) := by
  let d := s.card/2
  have hd : d ≤ l := by
    have h := Finset.card_le_univ s
    simp [Col] at h
    omega
  have sm : (∑ i ∈ s, (d-idx (σ i))) ≤ d*(d+1) := by
    rw [← deficit_sum l d hd,← Equiv.sum_comp σ (fun j => d-idx j)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h : (∑ _i ∈ s, d) ≤ ∑ i ∈ s, (idx (σ i) + (d-idx (σ i))) :=
    Finset.sum_le_sum fun i _ => by omega
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at h
  exact Nat.sub_le_iff_le_add.mpr (h.trans (Nat.add_le_add_left sm _))

def mirror (l : ℕ) : Equiv.Perm (Col l) := Equiv.sumCongr Fin.revPerm Fin.revPerm

theorem idx_mirror (i : Col l) : idx (mirror l i) = l-1-idx i := by
  cases i with
  | inl j | inr j =>
    change j.rev.val = l-1-j.val
    rw [Fin.val_rev]
    omega

variable {n k D : ℕ}

def weighted : Row k D → Bool := Sum.elim (fun _ => false) (fun _ => true)

def selected (f : Col l ↪ Row k D) : Finset (Col l) :=
  Finset.univ.filter fun j => weighted (f j)

theorem mat_cell (c : GaussianInt) (r : Row k D) (i : Col l)
    (h : weighted r = true) :
    J^(idx i) * star J^(idx (mirror l i)) ∣ mat n l k D c r i := by
  rw [idx_mirror]
  cases r with
  | inl j => contradiction
  | inr j =>
    cases i <;> exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem det_factor (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (17 : GaussianInt)^fee (selected f).card ∣ ((mat n l k D c).submatrix f id).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let s := selected f
  let A := mat n l k D c
  rw [← Equiv.prod_comp σ.symm (fun i => ((mat n l k D c).submatrix f id) (σ i) i)]
  simp only [Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ s))
  have h : (∏ j ∈ s, J^(idx (σ.symm j)) * star J^(idx (mirror l (σ.symm j)))) ∣
      ∏ j ∈ s, A (f j) (σ.symm j) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro j hj
    exact mat_cell _ _ _ (Finset.mem_filter.mp hj).2
  apply dvd_trans _ h
  rw [← pi_star,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum]
  exact mul_dvd_mul (pow_dvd_pow _ (exponent_bound s σ.symm))
    (pow_dvd_pow _ (exponent_bound s (σ.symm.trans (mirror l))))


theorem det_bound (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D)
    (ne : ((mat n l k D c).submatrix f id).det ≠ 0) :
    (17:ℝ)^fee (selected f).card ≤ mag ((mat n l k D c).submatrix f id).det := by
  obtain ⟨a,ha⟩ := det_factor n c f
  have na : a ≠ 0 := by
    intro e
    rw [e,mul_zero] at ha
    exact ne ha
  rw [ha,mag_mul]
  have g (m : ℕ) : mag (17^m) = (17:ℝ)^m := by
    have h17 : GaussianInt.toComplex 17 = (17:ℂ) := by exact map_ofNat _ _
    rw [mag,map_pow,norm_pow,h17]
    norm_num
  rw [g]
  exact le_mul_of_one_le_right (by positivity) (mag_lb na)

theorem large_minor (n : ℕ) {c : GaussianInt} (hc : c ≠ 0)
    (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2*l+2 ≤ 2*k+D) :
    ∃ f : Col l ↪ Row k D, (17:ℝ)^fee (selected f).card ≤
      mag ((mat n l k D c).submatrix f id).det := by
  obtain ⟨f,hf⟩ := minor_exists _ (mat_inj hc hl hln hk hd hc')
  exact ⟨f,det_bound n c f hf⟩

theorem no_short_from_minors (n : ℕ) {c : GaussianInt}
    (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2*l+2 ≤ 2*k+D)
    (small : ∀ f : Col l ↪ Row k D, mag ((mat n l k D c).submatrix f id).det <
      (17:ℝ)^fee (selected f).card) : ¬Short n c := by
  intro sc
  have ne : c ≠ 0 := by
    intro e
    have := sc.1
    simp [e] at this
  obtain ⟨f,hf⟩ := large_minor n ne hl hln hk hd hc'
  exact (small f).not_ge hf




end
end OMA.A274721.Interpolation
