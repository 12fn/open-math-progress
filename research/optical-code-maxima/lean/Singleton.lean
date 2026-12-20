import Code

namespace OOC
open Finset
variable {v k m : ℕ} [NeZero v] {A : Word v} {p q : Pt v}
def Mate (A : Word v) (p : Pt v) :=
  ∃ q ∈ A.offDiag, diff q = diff p ∧ q ≠ p ∧ q ≠ p.swap

omit [NeZero v] in
theorem mate_swap : Mate A p.swap ↔ Mate A p := by
  have f {t : Pt v} (h : Mate A t) : Mate A t.swap := by
    obtain ⟨q,hq,e,hn,hr⟩ := h
    have rev (r : Pt v) : diff r.swap = -diff r := (neg_sub _ _).symm
    refine ⟨_,(flip_mem _).mpr hq,by rw [rev,rev,e],
      fun h => hn (Prod.swap_injective h),?_⟩
    intro h
    exact hr (Prod.swap_injective (by rw [h,Prod.swap_swap]))
  exact ⟨fun h => by simpa using f h,f⟩

omit [NeZero v] in
theorem ns (hp : p ∈ A.offDiag) : p ≠ p.swap :=
  fun h => (mem_offDiag.mp hp).2.2 (congrArg Prod.fst h)

def fibre (A : Word v) (t : ZMod v) := (sides A).filter (fun p => diff p = t)

theorem mate_iff (au : Auto A) (hp : p ∈ sides A) :
    Mate A p ↔ 1 < (fibre A (diff p)).card := by
  have off := side_sub _ hp
  have hm : p ∈ fibre A (diff p) := mem_filter.mpr ⟨hp,rfl⟩
  constructor
  · rintro ⟨q,hq,e,hn,hr⟩
    have qhit : q ∈ hits A A (diff p) := by rw [← e]; exact hits_of_off hq
    have ne : diff p ≠ diff p.swap := by
      intro he
      have hh : p.swap ∈ hits A A (diff p) := by
        rw [he]; exact hits_of_off ((flip_mem _).mpr off)
      exact hr (pair_forced (au _ (nonzero off)) (hits_of_off off) qhit hh hn.symm (ns off))
    have rev (r : Pt v) : diff r.swap = -diff r := (neg_sub _ _).symm
    have hf := (mem_filter.mp hp).2
    have hq' : forward q := by
      rw [rev] at ne
      have nv : (diff p).val ≠ (-diff p).val := fun e => ne (ZMod.val_injective v e)
      simp only [forward,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
        rev,e,nv,false_and,or_false] at hf ⊢
      exact hf
    exact one_lt_card.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨hq,hq'⟩,e⟩,p,hm,hn⟩
  · intro h
    obtain ⟨q,hq,ne⟩ := exists_mem_ne h p
    obtain ⟨hq',e⟩ := mem_filter.mp hq
    refine ⟨q,side_sub _ hq',e,ne,?_⟩
    intro he
    subst q
    exact (backward off).mp (mem_filter.mp hq').2 (mem_filter.mp hp).2

theorem singleton (au : Auto A) (wt : A.card = k) (hm : k*(k-1)/2+1 = 2*m)
    (small : (supp A).card ≤ m) :
    ∃ r ∈ sides A, ∀ p ∈ A.offDiag, (Mate A p ↔ p ≠ r ∧ p ≠ r.swap) := by
  let f := fun t => (fibre A t).card
  have le : ∀ t ∈ supp A, f t ≤ 2 := fun t _ => atMost au (side_sub A) t
  have sum : ∑ t ∈ supp A, f t = k*(k-1)/2 := by
    rw [← sides_card wt]
    exact (card_eq_sum_card_fiberwise (s := sides A) (t := supp A)
      (f := diff) (fun p hp => mem_image_of_mem _ hp)).symm
  have ex : ∃ t ∈ supp A, f t < 2 := by
    by_contra! h
    have e := sum_const_nat (m := 2) (fun t ht => le_antisymm (le t ht) (h t ht))
    rw [sum] at e
    omega
  obtain ⟨t,ht,hl⟩ := ex
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
  have rest : ∀ u ∈ (supp A).erase (diff r), f u = 2 := by
    apply (sum_eq_sum_iff_of_le (s := (supp A).erase (diff r))
      (fun u hu => le u (mem_of_mem_erase hu))).mp
    have es := sum_erase_add (supp A) f ht
    have et := sum_le_sum (s := (supp A).erase (diff r))
      (fun u hu => le u (mem_of_mem_erase hu))
    rw [sum] at es
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem ht] at et ⊢
    omega
  have ff (p : Pt v) (hp : p ∈ sides A) : Mate A p ↔ p ≠ r ∧ p ≠ r.swap := by
    rw [mate_iff au hp]
    change 1 < f (diff p) ↔ _
    constructor
    · intro big
      refine ⟨fun h => ?_,fun h => ?_⟩
      · subst p; omega
      · subst p
        exact (backward (side_sub _ hr)).mp (mem_filter.mp hp).2 (mem_filter.mp hr).2
    · intro hn
      have hd : diff p ≠ diff r := by
        intro hd
        have hu : 1 < f (diff r) := one_lt_card.mpr
          ⟨p,mem_filter.mpr ⟨hp,hd⟩,r,mem_filter.mpr ⟨hr,rfl⟩,hn.1⟩
        omega
      rw [rest _ (mem_erase.mpr ⟨hd,mem_image_of_mem _ hp⟩)]
      decide
  refine ⟨r,hr,fun p hp => ?_⟩
  by_cases hf : forward p = true
  · exact ff p (mem_filter.mpr ⟨hp,hf⟩)
  · have hs := ff _ (mem_filter.mpr ⟨(flip_mem _).mpr hp,(backward hp).mpr hf⟩)
    rw [mate_swap] at hs
    have swap (a b : Pt v) : a.swap ≠ b ↔ a ≠ b.swap := by
      constructor <;> intro h e <;> apply h
      · rw [e,Prod.swap_swap]
      · rw [← e,Prod.swap_swap]
    rw [hs,swap,swap,Prod.swap_swap,and_comm]

end OOC
