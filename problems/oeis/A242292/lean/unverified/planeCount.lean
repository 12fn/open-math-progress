import plane
namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid
open scoped Polynomial.Bivariate
noncomputable section

abbrev Point := ℚ × ℚ
def delta (u : Point × Point) := u.2 - u.1
def sol (P : Finset Point) (f : ℚ[X][Y]) :=
  P.filter fun t => f.evalEval t.1 t.2 = 0

structure Thin (P : Finset Point) (H : ℕ) : Prop where
  inj : Set.InjOn (fun t : Point => t.1) ↑P
  lines : ∀ a b : ℚ, (P.filter fun t => t.2 = a*t.1+b).card ≤ H
  few : (P.offDiag.image delta).card ≤ 8*P.card
  big : 128*H^2 ≤ P.card

variable {P : Finset Point} {H : ℕ} {f : ℚ[X][Y]}

theorem invariant_count (ht : Thin P H) (hf : f ≠ 0)
    {a b : ℚ} (ha : a ≠ 0) (hd : f ∣ move a b f) :
    (sol P f).card ≤ H*f.natDegree := by
  obtain ⟨x,hx⟩ := section_ne hf
  let φ (t : Point) := t.2+(x-t.1)/a*b
  let g := f.map (evalRingHom x)
  have him : ∀ t ∈ sol P f, φ t ∈ g.roots.toFinset := by
    intro t ht
    have h := line_zero hd (mem_filter.mp ht).2 ((x-t.1)/a)
    rw [div_mul_cancel₀ _ ha,add_sub_cancel] at h
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hx).mpr
    unfold IsRoot
    rw [← eval₂_eq_eval_map,eval₂_evalRingHom]
    exact h
  apply le_trans _ (Nat.mul_le_mul_left H ((Multiset.toFinset_card_le g.roots).trans
    ((card_roots' _).trans natDegree_map_le)))
  apply card_le_mul_card_image_of_maps_to him
  intro y _
  apply le_trans _ (ht.lines (b/a) (y-x/a*b))
  apply card_le_card
  intro t ht
  obtain ⟨h1,h2⟩ := mem_filter.mp ht
  apply mem_filter.mpr
  refine ⟨(mem_filter.mp h1).1,?_⟩
  rw [← h2]
  unfold φ
  ring

theorem const_count (ht : Thin P H) (hf : f ≠ 0) (hd : f.natDegree = 0) :
    (sol P f).card ≤ degX f := by
  have h0 := eq_C_of_natDegree_eq_zero hd
  have hn : f.coeff 0 ≠ 0 := fun e => hf (h0.trans (by rw [e,map_zero]))
  refine le_trans ?_ ((Multiset.toFinset_card_le (f.coeff 0).roots).trans
    ((card_roots' _).trans (degX_coeff f _)))
  apply card_le_card_of_injOn Prod.fst
  · intro t h
    have he := (mem_filter.mp h).2
    rw [h0,evalEval_C] at he
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr he)
  intro t ht' u hu he
  exact ht.inj (mem_filter.mp ht').1 (mem_filter.mp hu).1 he

theorem moved_fiber (ht : Thin P H) (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    (hnd : ∀ a b : ℚ, a ≠ 0 → ¬ f ∣ move a b f) (c : Point) :
    ((sol P f).offDiag.filter fun u => delta u = c).card ≤ 2*degX f*f.natDegree := by
  let S := (sol P f).offDiag.filter fun u => delta u = c
  have info (u) (hu : u ∈ S) : u.1 ∈ P ∧ u.2 ∈ P ∧ u.1 ≠ u.2 ∧ u.2 = u.1+c := by
    obtain ⟨h,hc⟩ := mem_filter.mp hu
    obtain ⟨h1,h2,h3⟩ := mem_offDiag.mp h
    exact ⟨(mem_filter.mp h1).1,(mem_filter.mp h2).1,h3,by rw [← hc,delta,add_sub_cancel]⟩
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  have ha : c.1 ≠ 0 := by
    obtain ⟨h1,h2,h3,h4⟩ := info u hu
    intro he
    exact h3 (ht.inj h1 h2 (by simp only [h4,Prod.fst_add,he,add_zero]))
  let g := resultant f (move c.1 c.2 f)
  have hne : g ≠ 0 := move_nonzero _ _ hf hdeg (hnd _ _ ha)
  refine le_trans ?_ ((Multiset.toFinset_card_le g.roots).trans
    ((card_roots' _).trans (move_degree c.1 c.2 f)))
  apply card_le_card_of_injOn (fun u => u.1.1)
  · intro v hv
    obtain ⟨h1,h2,_⟩ := mem_offDiag.mp (mem_filter.mp hv).1
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hne).mpr
    apply move_root hdeg (mem_filter.mp h1).2
    have he := (mem_filter.mp h2).2
    rw [(info v hv).2.2.2] at he
    exact he
  intro v hv w hw he
  have he' := ht.inj (info v hv).1 (info w hw).1 he
  exact Prod.ext he' (by rw [(info v hv).2.2.2,(info w hw).2.2.2,he'])


theorem count_arith {A B p m H : ℕ} (ha : 0 < B) (hp : 128*H^2 ≤ p)
    (hm : m ≤ p) (hh : m*m-m ≤ 16*A*B*p) :
    H*m ≤ (A+B)*p := by
  have h1 : m^2 ≤ 17*(A+B)^2*p := by
    have h0 : 1 ≤ (A+B)^2 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [Nat.sub_le_iff_le_add.mp hh,hm,Nat.mul_le_mul_right p h0,Nat.mul_le_mul_right p
      (show A*B ≤ (A+B)^2 by nlinarith)]
  apply le_of_not_gt
  intro he
  have hs := Nat.pow_lt_pow_left he (by decide : (2:ℕ) ≠ 0)
  nlinarith only [hs,Nat.mul_le_mul_left (H^2) h1,Nat.mul_le_mul_right ((A+B)^2*p) hp,
    Nat.zero_le (H^2*(A+B)^2*p)]

theorem irred_count (ht : Thin P H) (hf : Irreducible f) :
    H*(sol P f).card ≤ (degX f+f.natDegree)*P.card := by
  have hp : H ≤ P.card := by have := ht.big; nlinarith [Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) H]
  rcases Nat.eq_zero_or_pos f.natDegree with hdeg|hdeg
  · rw [hdeg,add_zero,mul_comm]
    exact Nat.mul_le_mul (const_count ht hf.ne_zero hdeg) hp
  by_cases hnd : ∀ a b : ℚ, a ≠ 0 → ¬ f ∣ move a b f
  · apply count_arith hdeg ht.big (card_le_card (filter_subset _ _))
    have him : ∀ u ∈ (sol P f).offDiag, delta u ∈ P.offDiag.image delta := by
      intro u hu
      obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hu
      exact mem_image.mpr ⟨u,mem_offDiag.mpr
        ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,h₃⟩,rfl⟩
    have he := card_le_mul_card_image_of_maps_to him _
      (fun c _ => moved_fiber ht hf hdeg.ne' hnd c)
    rw [offDiag_card] at he
    exact (he.trans (Nat.mul_le_mul_left _ ht.few)).trans_eq (by ring)
  push Not at hnd
  obtain ⟨a,b,ha,hd⟩ := hnd
  apply (Nat.mul_le_mul_left H (invariant_count ht hf.ne_zero ha hd)).trans
  have hu : H^2 ≤ P.card := by have := ht.big; omega
  nlinarith only [Nat.mul_le_mul_right f.natDegree hu,Nat.zero_le (degX f*P.card)]



theorem all_count (ht : Thin P H) (f : ℚ[X][Y]) (hf : f ≠ 0) :
    H*(sol P f).card ≤ (degX f+f.natDegree)*P.card := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx =>
    have he : sol P x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hx.map (evalEvalRingHom i.1 i.2)).ne_zero (mem_filter.mp hi).2
    simp [he]
  | h₃ a p ha hp ih =>
    have hsub : sol P (p*a) ⊆ sol P p ∪ sol P a := by
      intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [evalEval_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [degX_mul hp.ne_zero ha,natDegree_mul hp.ne_zero ha]
    exact (Nat.mul_le_mul_left H hu).trans (by
      rw [mul_add]
      exact (Nat.add_le_add (irred_count ht hp.irreducible) (ih ha)).trans_eq (by ring))

theorem find_line {P : Finset Point} (hinj : Set.InjOn (fun t : Point => t.1) ↑P)
    (hfew : (P.offDiag.image delta).card ≤ 8*P.card) (hbig : 128*H^2 ≤ P.card)
    (hf : f ≠ 0) (hdeg : degX f + f.natDegree < H)
    (hz : ∀ t ∈ P, f.evalEval t.1 t.2 = 0) :
    ∃ a b : ℚ, H < (P.filter fun t => t.2 = a*t.1+b).card := by
  by_contra! h
  have ht : Thin P H := ⟨hinj,h,hfew,hbig⟩
  have hh := all_count ht f hf
  have he : sol P f = P := filter_true_of_mem hz
  rw [he] at hh
  have hH : 0 < H := by omega
  exact (Nat.mul_lt_mul_of_pos_right hdeg (lt_of_lt_of_le (by positivity) hbig)).not_ge hh

#print axioms find_line
end
end PrimeCollision.Plane

