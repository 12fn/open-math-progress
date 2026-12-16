import smallpower
import encode

namespace PrimeCollision.RealGrid
open Finset Polynomial ZeroGrid
open scoped Polynomial.Bivariate
noncomputable section
variable {n m q I J : ℕ} {Z : ℕ × ℕ →+ ℕ} {f : ℚ[X][Y]}

def rect (I J : ℕ) := range I ×ˢ range J
def shift (I J : ℕ) (u : (ℕ × ℕ) × (ℕ × ℕ)) :=
  (u.2.1+I-u.1.1,u.2.2+J-u.1.2)

def rectZeros (n I J : ℕ) (Z : ℕ × ℕ →+ ℕ) (f : ℚ[X][Y]) :=
  (rect I J).filter fun i => f.evalEval (Z i : ℚ) (yy n i : ℚ) = 0

theorem mem_rect {i : ℕ × ℕ} : i ∈ rect I J ↔ i.1 < I ∧ i.2 < J := by simp [rect]

theorem shift_eq {u v : (ℕ × ℕ) × (ℕ × ℕ)} (hu : u.1 ∈ rect I J) (hv : v.1 ∈ rect I J)
    (he : shift I J u = shift I J v) : u.2 + v.1 = v.2 + u.1 := by
  rw [mem_rect] at hu hv
  simp only [shift,Prod.mk.injEq] at he
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega

theorem shift_coords {u v : (ℕ × ℕ) × (ℕ × ℕ)} (hn : 0 < n)
    (hu : u.1 ∈ rect I J) (hv : v.1 ∈ rect I J) (he : shift I J u = shift I J v) :
    (Z v.1 : ℚ) + ((Z u.2 : ℚ) - Z u.1) = Z v.2 ∧
    (yy n u.2 : ℚ) / yy n u.1 * yy n v.1 = yy n v.2 := by
  have hx := congrArg (Z) (shift_eq hu hv he)
  have hy := congrArg (yy n) (shift_eq hu hv he)
  rw [map_add,map_add] at hx
  rw [yy_add,yy_add] at hy
  constructor
  · have : (Z u.2 : ℚ) + Z v.1 = Z v.2 + (Z u.1 : ℚ) := by exact_mod_cast hx
    linarith only [this]
  · rw [div_mul_eq_mul_div,div_eq_iff (by exact_mod_cast (yy_pos hn u.1).ne')]
    exact_mod_cast hy

theorem rect_fiber_bound (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) (c : ℕ × ℕ) :
    ((rectZeros n I J Z f).offDiag.filter fun u => shift I J u = c).card ≤ 2 * degX f * f.natDegree := by
  let F := (rectZeros n I J Z f).offDiag.filter fun u => shift I J u = c
  have hF (u) (hu : u ∈ F) : u.1 ∈ rect I J ∧ u.2 ∈ rect I J ∧ u.1 ≠ u.2 ∧ shift I J u = c := by
    obtain ⟨h,hc⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp h
    exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,h₃,hc⟩
  change F.card ≤ _
  rcases eq_empty_or_nonempty F with h|⟨u,hu⟩
  · simp [h]
  let a := (Z u.2 : ℚ) - Z u.1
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
  apply card_le_card_of_injOn (fun v => (Z v.1 : ℚ))
  · intro v hv
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp (mem_filter.mp hv).1
    obtain ⟨he₁,he₂⟩ := shift_coords (Z := Z) hn (hF u hu).1 (hF v hv).1
      ((hF u hu).2.2.2.trans (hF v hv).2.2.2.symm)
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hR).mpr
    apply resultant_root hdeg (mem_filter.mp h₁).2
    unfold a b
    rw [he₁,he₂]
    exact (mem_filter.mp h₂).2
  intro v hv w hw he
  have he' : v.1 = w.1 := hm (hF v hv).1 (hF w hw).1 (Nat.cast_injective (R := ℚ) he)
  have hsum := shift_eq (hF v hv).1 (hF w hw).1 ((hF v hv).2.2.2.trans (hF w hw).2.2.2.symm)
  rw [he'] at hsum
  exact Prod.ext he' (add_right_cancel hsum)


theorem rect_pair_bound (hIJ : I*J = m*m) (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) :
    (rectZeros n I J Z f).card * (rectZeros n I J Z f).card - (rectZeros n I J Z f).card ≤
      8*m*m*degX f*f.natDegree := by
  have hm' : ∀ u ∈ (rectZeros n I J Z f).offDiag, shift I J u ∈ rect (2*I) (2*J) := by
    intro u hu
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hu
    have := mem_rect.mp (mem_filter.mp h₂).1
    apply mem_rect.mpr
    unfold shift
    constructor <;> dsimp <;> omega
  have h := card_le_mul_card_image_of_maps_to hm' _ (fun c _ => rect_fiber_bound hn hm hq hd hq2
    hf hdeg hr hs hrs c)
  rw [offDiag_card,rect,card_product,card_range,card_range] at h
  exact h.trans_eq (by rw [mul_assoc 8 m m,← hIJ]; ring)

theorem rect_single_bound (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hf : f ≠ 0)
    (h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree) :
    (rectZeros n I J Z f).card ≤ degX f := by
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
  apply card_le_card_of_injOn (fun i => (Z i : ℚ))
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    rw [he,evalEval_mul,evalEval_C,evalEval_pow,evalEval_X] at hi'
    exact Multiset.mem_toFinset.mpr ((mem_roots hlead).mpr
      ((mul_eq_zero.mp hi').resolve_right (pow_ne_zero _ (by exact_mod_cast (yy_pos hn i).ne'))))
  intro i hi j hj heq
  exact hm (mem_filter.mp hi).1 (mem_filter.mp hj).1 (Nat.cast_injective (R := ℚ) heq)

theorem rect_irreducible_zeros (hIJ : I*J = m*m) (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) (hf : Irreducible f) {R : ℕ} (hr : 0 < R) :
    R*(rectZeros n I J Z f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  by_cases h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree
  · exact Nat.mul_le_mul (by omega) ((rect_single_bound hn hm hf.ne_zero h).trans (by omega))
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  have hdeg : 0 < f.natDegree := by
    have := le_of_not_gt (mt coeff_eq_zero_of_natDegree_lt hj)
    omega
  exact pair_arithmetic hdeg (rect_pair_bound hIJ hn hm hq hd hq2 hf hdeg.ne' hj
    (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf.ne_zero) hj') hr



theorem rect_zero_bound (hIJ : I*J = m*m) (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (f : ℚ[X][Y]) (hf : f ≠ 0) :
    R*(rectZeros n I J Z f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx =>
    have he : rectZeros n I J Z x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hx.map (evalEvalRingHom (Z i : ℚ) (yy n i : ℚ))).ne_zero (mem_filter.mp hi).2
    simp [he]
  | h₃ a p ha hp ih =>
    have hsub : rectZeros n I J Z (p*a) ⊆ rectZeros n I J Z p ∪ rectZeros n I J Z a := by
      intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [evalEval_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [degX_mul hp.ne_zero ha,natDegree_mul hp.ne_zero ha]
    have h₁ := rect_irreducible_zeros hIJ hn hm hq hd hq2 hp.irreducible hr
    have h₂ := ih ha
    exact (Nat.mul_le_mul_left R hu).trans (by rw [mul_add]; exact (Nat.add_le_add h₁ h₂).trans_eq (by ring))

theorem rect_grid_nonzero (hIJ : I*J = m*m) (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (hf : f ≠ 0)
    (hbig : (2*m+R)*(degX f + R^2*f.natDegree) < R*(m*m)) :
    ∃ i ∈ rect I J, f.evalEval (Z i : ℚ) (yy n i : ℚ) ≠ 0 := by
  by_contra! h
  have he : rectZeros n I J Z f = rect I J := filter_true_of_mem h
  have hu := rect_zero_bound hIJ hn hm hq hd hq2 hr f hf
  rw [he,rect,card_product,card_range,card_range,hIJ] at hu
  exact hbig.not_ge hu





def abscissa (v N : ℕ) : ℕ × ℕ →+ ℕ where
  toFun i := i.1*v+i.2*N
  map_zero' := by simp
  map_add' i j := by simp only [Prod.fst_add,Prod.snd_add]; ring

theorem real_grid_contradiction {p v N D X S T R : ℕ}
    (hv : 0 < v) (hp : p^v ≤ 2^N) (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N)
    (hX : 0 < X) (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D)
    (hd : 0 < D) (ht : T ≤ D) (hlo : 100*D ≤ T*S)
    (hS : 0 < S) (hr : 0 < R) (hIJ : I*J = m*m) (hJ : J*S ≤ v)
    (hmax : I*v+J*N ≤ X) (hbig : (2*m+R)*(T+R^2*S) < R*(m*m))
    (hp' : 0 < p) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2) : False := by
  let Z := abscissa v N
  have hlim (i : ℕ × ℕ) (hi : i ∈ rect I J) : i.2*S ≤ v ∧ i.1*v+i.2*N ≤ X := by
    obtain ⟨h1,h2⟩ := mem_rect.mp hi
    exact ⟨(Nat.mul_le_mul_right _ h2.le).trans hJ,
      (Nat.add_le_add (Nat.mul_le_mul_right _ h1.le) (Nat.mul_le_mul_right _ h2.le)).trans hmax⟩
  have hinj : Set.InjOn Z (rect I J) := by
    intro i hi j hj he
    obtain ⟨hi',hi''⟩ := hlim i hi
    exact yy_inj hp' hq hqp hq2 (value_inj hv hp hb hd hS hi' (hlim j hj).1
      ((Nat.mul_le_mul_left _ hi'').trans hs) he)
  obtain ⟨c,hc',hval⟩ := near_vanish hv hp hb hX hx hs hc hd ht hlo
  obtain ⟨i,hi,hi'⟩ := rect_grid_nonzero hIJ hp' hinj hq hqp hq2 hr (bpoly_nonzero hc')
    ((Nat.mul_le_mul_left _ (Nat.add_le_add (bpoly_X c)
      (Nat.mul_le_mul_left _ (bpoly_Y c)))).trans_lt hbig)
  apply hi'
  rw [bpoly_eval]
  have hzero : ZeroGrid.polyVal c (Z i) (yy p i) = 0 := hval i.1 i.2 (hlim i hi).1 (hlim i hi).2
  rw [hzero,Int.cast_zero]

#print axioms real_grid_contradiction
end
end PrimeCollision.RealGrid

