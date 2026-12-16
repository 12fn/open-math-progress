import Mathlib

namespace PrimeCollision
namespace ZeroGrid

open Polynomial Finset
open scoped Polynomial.Bivariate
noncomputable section

def degX (f : ℚ[X][Y]) := (Bivariate.swap f).natDegree

theorem coeff_swap (f : ℚ[X][Y]) (i j : ℕ) :
    ((Bivariate.swap f).coeff i).coeff j = (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,coeff_add,hf,hg]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add,coeff_add,hf,hg]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp [coeff_monomial, *]

theorem degX_coeff (f : ℚ[X][Y]) (j : ℕ) : (f.coeff j).natDegree ≤ degX f := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [← coeff_swap, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]

theorem degX_mul {f g : ℚ[X][Y]} (hf : f ≠ 0) (hg : g ≠ 0) :
    degX (f*g) = degX f + degX g := by
  unfold degX
  rw [map_mul,natDegree_mul (by simpa using hf) (by simpa using hg)]

def translate (a b : ℚ) (f : ℚ[X][Y]) : ℚ[X][Y] :=
  (f.map (taylorAlgHom a).toRingHom).comp (C (C b)*Y)

theorem translate_coeff (a b : ℚ) (f : ℚ[X][Y]) (j : ℕ) :
    (translate a b f).coeff j = taylor a (f.coeff j) * C b ^ j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    unfold translate at *
    rw [Polynomial.map_add,add_comp,coeff_add,hf,hg,coeff_add,map_add,add_mul]
  | monomial m c =>
    unfold translate
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      mul_comp,C_comp,pow_comp,X_comp,mul_pow,← mul_assoc,← C_pow,← C_mul,coeff_C_mul_X_pow]
    by_cases he : m = j
    · subst m
      simp
    · simp [Ne.symm he]

theorem translate_eval (a b x y : ℚ) (f : ℚ[X][Y]) :
    (translate a b f).evalEval x y = f.evalEval (x+a) (b*y) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    unfold translate at *
    rw [Polynomial.map_add,add_comp,evalEval_add,hf,hg,evalEval_add]
  | monomial m c =>
    unfold translate
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      mul_comp,C_comp,pow_comp,X_comp]
    simp [evalEval_C,taylor_eval]


theorem deg_translate (a b : ℚ) (f : ℚ[X][Y]) :
    (translate a b f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [translate_coeff,coeff_eq_zero_of_natDegree_lt hj,map_zero,zero_mul]

theorem deg_trans_coeff (a b : ℚ) (f : ℚ[X][Y]) (j : ℕ) :
    ((translate a b f).coeff j).natDegree ≤ degX f := by
  rw [translate_coeff,← C_pow]
  apply natDegree_mul_le.trans
  rw [natDegree_taylor,natDegree_C,add_zero]
  exact degX_coeff f _

theorem sylvester_bound (a b : ℚ) (f : ℚ[X][Y]) :
    (resultant f (translate a b f)).natDegree ≤ 2 * degX f * f.natDegree := by
  let g := translate a b f
  have hentry : ∀ i j, ((sylvester f g f.natDegree g.natDegree) i j).natDegree ≤ degX f := by
    intro i j
    induction j using Fin.addCases
    · rw [sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact deg_trans_coeff _ _ _ _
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
  nlinarith only [Nat.mul_le_mul_right (degX f) (deg_translate a b f)]


theorem translate_not_dvd {b : ℚ} (a : ℚ) (hb : 0 < b) (hb1 : b ≠ 1)
    {f : ℚ[X][Y]} {i j : ℕ} (hi : f.coeff i ≠ 0) (hj : f.coeff j ≠ 0) (hij : i ≠ j) :
    ¬ f ∣ translate a b f := by
  have hn : f ≠ 0 := by intro e; simp [e] at hi
  have hne : translate a b f ≠ 0 := by
    intro e
    have he := congrArg (fun p : ℚ[X][Y] => p.coeff i) e
    simp only [translate_coeff,coeff_zero] at he
    exact (mul_ne_zero (by simpa using hi) (pow_ne_zero _ (by simpa using hb.ne'))) he
  rintro ⟨g,hg⟩
  have hg' : g ≠ 0 := by intro e; simp [e] at hg; contradiction
  have hdeg := deg_translate a b f
  rw [hg,natDegree_mul hn hg'] at hdeg
  have hgc := eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)
  have he (r : ℕ) (hr : f.coeff r ≠ 0) : b^r = (g.coeff 0).leadingCoeff := by
    have he := translate_coeff a b f r
    rw [hg,hgc,coeff_mul_C] at he
    have hh := congrArg leadingCoeff he
    rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_taylor,leadingCoeff_pow,leadingCoeff_C] at hh
    exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hr) hh.symm
  exact hij (pow_right_injective₀ hb hb1 ((he i hi).trans (he j hj).symm))

theorem resultant_nonzero {b : ℚ} (a : ℚ) (hb : 0 < b) (hb1 : b ≠ 1)
    {f : ℚ[X][Y]} (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {i j : ℕ} (hi : f.coeff i ≠ 0) (hj : f.coeff j ≠ 0) (hij : i ≠ j) :
    resultant f (translate a b f) ≠ 0 := by
  let K := FractionRing ℚ[X]
  let φ := algebraMap ℚ[X] K
  have hφ := IsFractionRing.injective ℚ[X] K
  have hp := hf.isPrimitive hdeg
  have hir : Irreducible (f.map φ) :=
    (hp.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have hnd := translate_not_dvd a hb hb1 hi hj hij
  have hc : IsCoprime (f.map φ) ((translate a b f).map φ) :=
    hir.coprime_iff_not_dvd.mpr (mt (hp.dvd_iff_fraction_map_dvd_fraction_map K).mpr hnd)
  have h := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hφ,natDegree_map_eq_of_injective hφ,resultant_map_map] at h
  exact fun e => h (by rw [e,map_zero])


theorem resultant_root {x y a b : ℚ} {f : ℚ[X][Y]} (hdeg : f.natDegree ≠ 0)
    (hf : f.evalEval x y = 0) (hg : f.evalEval (x+a) (b*y) = 0) :
    (resultant f (translate a b f)).IsRoot x := by
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant f (translate a b f)
    le_rfl le_rfl (Or.inl hdeg)
  have h := congrArg (evalEval x y) he
  rw [evalEval_add,evalEval_mul,evalEval_mul,translate_eval,hf,hg,evalEval_C,zero_mul,
    zero_mul,zero_add] at h
  exact h.symm

def square (m : ℕ) := range m ×ˢ range m
def xx (n : ℕ) (i : ℕ × ℕ) : ℕ := i.1 + i.2*n
def yy (n : ℕ) (i : ℕ × ℕ) : ℕ := 2^i.1 * n^i.2
def diff (m : ℕ) (u : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (u.2.1+m-u.1.1,u.2.2+m-u.1.2)
def zeros (n m : ℕ) (f : ℚ[X][Y]) : Finset (ℕ × ℕ) :=
  (square m).filter fun i => f.evalEval (xx n i : ℚ) (yy n i : ℚ) = 0

variable {n m q : ℕ} {i j : ℕ × ℕ} {f : ℚ[X][Y]}

theorem mem_square : i ∈ square m ↔ i.1 < m ∧ i.2 < m := by simp [square]

theorem xx_inj (hm : m ≤ n) (hi : i ∈ square m) (hj : j ∈ square m)
    (he : xx n i = xx n j) : i = j := by
  have hi' := (mem_square.mp hi).1
  have hj' := (mem_square.mp hj).1
  have hn : 0 < n := by omega
  have e := congrArg (· % n) he
  unfold xx at *
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (hi'.trans_le hm),Nat.mod_eq_of_lt (hj'.trans_le hm)] at e
  rw [e] at he
  exact Prod.ext e (Nat.eq_of_mul_eq_mul_right hn (Nat.add_left_cancel he))

theorem yy_pos (hn : 0 < n) (i : ℕ × ℕ) : 0 < yy n i := by unfold yy; positivity

theorem yy_le_aux (hn : 0 < n) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (he : yy n i = yy n j) : i.2 ≤ j.2 := by
  by_contra! h
  have hdv : q ∣ n^(i.2-j.2) := hd.trans (dvd_pow_self _ (by omega))
  unfold yy at he
  rw [← Nat.sub_add_cancel h.le,pow_add,← mul_assoc] at he
  have hh := Nat.eq_of_mul_eq_mul_right (pow_pos hn j.2) he
  exact hq2 (hq.dvd_of_dvd_pow (hh ▸ dvd_mul_of_dvd_right hdv _ : q ∣ 2^j.1))

theorem yy_inj (hn : 0 < n) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (he : yy n i = yy n j) : i = j := by
  have h := le_antisymm (yy_le_aux hn hq hd hq2 he) (yy_le_aux hn hq hd hq2 he.symm)
  unfold yy at he
  rw [h] at he
  exact Prod.ext (Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right (pow_pos hn _) he)) h

theorem diff_eq {u v : (ℕ × ℕ) × (ℕ × ℕ)} (hu : u.1 ∈ square m) (hv : v.1 ∈ square m)
    (he : diff m u = diff m v) : u.2 + v.1 = v.2 + u.1 := by
  rw [mem_square] at hu hv
  simp only [diff,Prod.mk.injEq] at he
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega


theorem xx_add (i j : ℕ × ℕ) (n : ℕ) : xx n (i+j) = xx n i + xx n j := by
  simp only [xx,Prod.fst_add,Prod.snd_add]
  ring

theorem yy_add (i j : ℕ × ℕ) (n : ℕ) : yy n (i+j) = yy n i * yy n j := by
  simp only [yy,Prod.fst_add,Prod.snd_add,pow_add]
  ring

theorem diff_coords {u v : (ℕ × ℕ) × (ℕ × ℕ)} (hn : 0 < n)
    (hu : u.1 ∈ square m) (hv : v.1 ∈ square m) (he : diff m u = diff m v) :
    (xx n v.1 : ℚ) + ((xx n u.2 : ℚ) - xx n u.1) = xx n v.2 ∧
    (yy n u.2 : ℚ) / yy n u.1 * yy n v.1 = yy n v.2 := by
  have hx := congrArg (xx n) (diff_eq hu hv he)
  have hy := congrArg (yy n) (diff_eq hu hv he)
  rw [xx_add,xx_add] at hx
  rw [yy_add,yy_add] at hy
  constructor
  · have : (xx n u.2 : ℚ) + xx n v.1 = xx n v.2 + (xx n u.1 : ℚ) := by exact_mod_cast hx
    linarith only [this]
  · rw [div_mul_eq_mul_div,div_eq_iff (by exact_mod_cast (yy_pos hn u.1).ne')]
    exact_mod_cast hy

theorem fiber_bound (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) (c : ℕ × ℕ) :
    ((zeros n m f).offDiag.filter fun u => diff m u = c).card ≤ 2 * degX f * f.natDegree := by
  let F := (zeros n m f).offDiag.filter fun u => diff m u = c
  have hF (u) (hu : u ∈ F) : u.1 ∈ square m ∧ u.2 ∈ square m ∧ u.1 ≠ u.2 ∧ diff m u = c := by
    obtain ⟨h,hc⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp h
    exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,h₃,hc⟩
  change F.card ≤ _
  rcases eq_empty_or_nonempty F with h|⟨u,hu⟩
  · simp [h]
  let a := (xx n u.2 : ℚ) - xx n u.1
  let b := (yy n u.2 : ℚ) / yy n u.1
  have hb : 0 < b := div_pos (by exact_mod_cast yy_pos hn _) (by exact_mod_cast yy_pos hn _)
  have hb1 : b ≠ 1 := by
    intro he
    have he1 := (div_eq_one_iff_eq (by exact_mod_cast (yy_pos hn u.1).ne')).mp he
    exact (hF u hu).2.2.1 (yy_inj hn hq hd hq2 (by exact_mod_cast he1.symm))
  let R := resultant f (translate a b f)
  have hR : R ≠ 0 := resultant_nonzero a hb hb1 hf hdeg hr hs hrs
  refine le_trans ?_ ((Multiset.toFinset_card_le R.roots).trans
    ((card_roots' _).trans (sylvester_bound a b f)))
  apply card_le_card_of_injOn (fun v => (xx n v.1 : ℚ))
  · intro v hv
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp (mem_filter.mp hv).1
    obtain ⟨he₁,he₂⟩ := diff_coords hn (hF u hu).1 (hF v hv).1
      ((hF u hu).2.2.2.trans (hF v hv).2.2.2.symm)
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hR).mpr
    apply resultant_root hdeg (mem_filter.mp h₁).2
    unfold a b
    rw [he₁,he₂]
    exact (mem_filter.mp h₂).2
  intro v hv w hw he
  have he' : v.1 = w.1 := xx_inj hm (hF v hv).1 (hF w hw).1 (Nat.cast_injective (R := ℚ) he)
  have hsum := diff_eq (hF v hv).1 (hF w hw).1 ((hF v hv).2.2.2.trans (hF w hw).2.2.2.symm)
  rw [he'] at hsum
  exact Prod.ext he' (add_right_cancel hsum)


theorem pair_bound (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) :
    (zeros n m f).card * (zeros n m f).card - (zeros n m f).card ≤
      8*m*m*degX f*f.natDegree := by
  have hm' : ∀ u ∈ (zeros n m f).offDiag, diff m u ∈ square (2*m) := by
    intro u hu
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hu
    have := mem_square.mp (mem_filter.mp h₂).1
    apply mem_square.mpr
    unfold diff
    constructor <;> dsimp <;> omega
  have h := card_le_mul_card_image_of_maps_to hm' _ (fun c _ => fiber_bound hn hm hq hd hq2
    hf hdeg hr hs hrs c)
  rw [offDiag_card, square,card_product,card_range] at h
  exact h.trans_eq (by ring)

theorem single_bound (hn : 0 < n) (hm : m ≤ n) (hf : f ≠ 0)
    (h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree) :
    (zeros n m f).card ≤ degX f := by
  have hlead : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have he : f = C (f.coeff f.natDegree)*Y^f.natDegree := by
    apply Polynomial.ext
    intro j
    rw [coeff_C_mul_X_pow]
    split
    · subst j; rfl
    · exact by_contra fun hj => ‹j ≠ f.natDegree› (h j hj)
  refine le_trans ?_ ((Multiset.toFinset_card_le (f.coeff f.natDegree).roots).trans
    ((card_roots' _).trans (degX_coeff f _)))
  apply card_le_card_of_injOn (fun i => (xx n i : ℚ))
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    rw [he,evalEval_mul,evalEval_C,evalEval_pow,evalEval_X] at hi'
    exact Multiset.mem_toFinset.mpr ((mem_roots hlead).mpr
      ((mul_eq_zero.mp hi').resolve_right (pow_ne_zero _ (by exact_mod_cast (yy_pos hn i).ne'))))
  intro i hi j hj heq
  exact xx_inj hm (mem_filter.mp hi).1 (mem_filter.mp hj).1 (Nat.cast_injective (R := ℚ) heq)

theorem pair_arithmetic {z A B R : ℕ} (hb : 0 < B) (hp : z*z-z ≤ 8*m*m*A*B) (hr : 0 < R) :
    R*z ≤ (2*m+R)*(A+R^2*B) := by
  have hz : (z-1)^2 ≤ 8*m*m*A*B := by
    rcases z with _|z
    · simp
    rw [Nat.succ_sub_one]
    exact le_trans (show z^2 ≤ z.succ*z.succ-z.succ by
      rw [Nat.le_sub_iff_add_le (Nat.le_mul_of_pos_left _ (by omega))]
      nlinarith) hp
  have he : R*(z-1) ≤ 2*m*(A+R^2*B) := by
    apply le_of_not_gt
    intro h
    apply (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)).not_ge
    rw [mul_pow]
    exact (Nat.mul_le_mul_left (R^2) hz).trans (by
      nlinarith only [Nat.zero_le ((2*m*A)^2),Nat.zero_le ((2*m*R^2*B)^2)])
  have hu : R ≤ R*(A+R^2*B) := Nat.le_mul_of_pos_right _ (by positivity)
  rw [add_mul]
  exact le_trans (show R*z ≤ R*(z-1)+R by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega))
    (Nat.add_le_add he hu)

theorem irreducible_zeros (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) (hf : Irreducible f) {R : ℕ} (hr : 0 < R) :
    R*(zeros n m f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  by_cases h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree
  · exact Nat.mul_le_mul (by omega) ((single_bound hn hm hf.ne_zero h).trans (by omega))
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  have hdeg : 0 < f.natDegree := by
    have := le_of_not_gt (mt coeff_eq_zero_of_natDegree_lt hj)
    omega
  exact pair_arithmetic hdeg (pair_bound hn hm hq hd hq2 hf hdeg.ne' hj
    (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf.ne_zero) hj') hr



theorem zero_bound (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (f : ℚ[X][Y]) (hf : f ≠ 0) :
    R*(zeros n m f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx =>
    have he : zeros n m x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hx.map (evalEvalRingHom (xx n i : ℚ) (yy n i : ℚ))).ne_zero (mem_filter.mp hi).2
    simp [he]
  | h₃ a p ha hp ih =>
    have hsub : zeros n m (p*a) ⊆ zeros n m p ∪ zeros n m a := by
      intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [evalEval_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [degX_mul hp.ne_zero ha,natDegree_mul hp.ne_zero ha]
    have h₁ := irreducible_zeros hn hm hq hd hq2 hp.irreducible hr
    have h₂ := ih ha
    exact (Nat.mul_le_mul_left R hu).trans (by rw [mul_add]; exact (Nat.add_le_add h₁ h₂).trans_eq (by ring))

theorem grid_nonzero (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (hf : f ≠ 0)
    (hbig : (2*m+R)*(degX f + R^2*f.natDegree) < R*(m*m)) :
    ∃ i ∈ square m, f.evalEval (xx n i : ℚ) (yy n i : ℚ) ≠ 0 := by
  by_contra! h
  have he : zeros n m f = square m := filter_true_of_mem h
  have hu := zero_bound hn hm hq hd hq2 hr f hf
  rw [he,square,card_product,card_range] at hu
  exact hbig.not_ge hu



end
end ZeroGrid
end PrimeCollision
