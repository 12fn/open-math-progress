import Count

open Finset
namespace Plane.OrderSeven

variable {A : Type} [Fintype A] [DecidableEq A] (G : Design A)
def valid (p l : A → C) :=
  (∀ x, p x ∉ word G l x) ∧
  ∀ x y, p x = p y → word G l x = word G l y → x = y

lemma cap (p l : A → C) (hp : valid G p l) (i : C) (D : Finset C)
    (hd : ∀ v ∈ fibre p i, word G l v ⊆ D) : #(fibre p i) + #(fibre p i) ≤ 2^#D := by
  let a := fibre p i
  let f := word G l
  let g (v : A) := D \ f v
  have hf : Set.InjOn f ↑a := by
    intro x hx y hy h
    exact hp.2 x y (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) h
  have hg : Set.InjOn g ↑a := by
    intro x hx y hy h
    apply hf hx hy
    unfold f
    rw [← Finset.sdiff_sdiff_eq_self (hd x hx), ← Finset.sdiff_sdiff_eq_self (hd y hy)]
    exact congrArg (fun z => D \ z) h
  have dis : Disjoint (a.image f) (a.image g) := by
    rw [disjoint_left]
    intro s hs ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    obtain ⟨y,_,he⟩ := mem_image.mp ht
    have pos : 0 < #(G.N x ∩ G.N y) := by
      by_cases h : x = y
      · simp [h,G.reg]
      · rw [G.uniq _ _ h]; decide
    obtain ⟨w,hw⟩ := card_pos.mp pos
    have hx : l w ∈ f x := mem_image_of_mem _ (mem_inter.mp hw).1
    rw [← he] at hx
    exact (mem_sdiff.mp hx).2 (mem_image_of_mem _ (mem_inter.mp hw).2)
  have sub : a.image f ∪ a.image g ⊆ D.powerset := by
    intro s hs
    apply mem_powerset.mpr
    rcases mem_union.mp hs with h|h
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact hd v hv
    · obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact sdiff_subset
  have := card_le_card sub
  rw [card_union_of_disjoint dis, card_image_iff.mpr hf, card_image_iff.mpr hg,card_powerset] at this
  exact this

lemma regularCap {p l : A → C} (h : valid G p l) (i : C) : #(fibre p i) ≤ 16 := by
  have aux : ∀ v ∈ fibre p i, word G l v ⊆ univ.erase i := by
    intro v hv j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact h.1 v (by rwa [(mem_filter.mp hv).2])
  have c := cap G p l h i _ aux
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at c
  omega

lemma full {p l : A → C} (h : valid G p l) (m : C) : 1 ≤ #(fibre l m) := by
  by_contra fail
  have bd (i : C) : #(fibre p i) ≤ 8 + if i=m then 8 else 0 := by
    by_cases e : i = m
    · simpa [e] using regularCap G h m
    rw [if_neg e]
    have aux : ∀ v ∈ fibre p i, word G l v ⊆ (univ.erase i).erase m := by
      intro v hv j hj
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
      · rintro rfl
        obtain ⟨w,_,hw⟩ := mem_image.mp hj
        exact fail (card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩)
      · rintro rfl
        exact h.1 v (by rwa [(mem_filter.mp hv).2])
    have c := cap G p l h i _ aux
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm e, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at c
    omega
  have t := sum_le_sum (s:=univ) (fun i _ => bd i)
  rw [total G] at t
  simp [sum_add_distrib,C] at t

def pairs : Finset (C × Finset C) :=
  (univ ×ˢ (univ : Finset C).powerset).filter (fun z => z.1 ∉ z.2)
def excess (z : C × Finset C) := #z.2 - 2
set_option maxHeartbeats 1000000 in
lemma budget : ∑ z ∈ pairs, excess z = 138 := by decide +kernel

theorem exclusion {p l : A → C} (h : valid G p l) (h' : valid G l p)
    (cross : (∀ i, 1 ≤ #(fibre p i)) → (∀ i, 1 ≤ #(fibre l i)) →
      ∀ x y, p x = l y → word G l x ≠ word G p y) : False := by
  have fp := full G h'
  have fl := full G h
  have bp := bottom G p (fun i => ⟨fp i,regularCap G h i⟩)
  have bl := bottom G l (fun i => ⟨fl i,regularCap G h' i⟩)
  let key : A ⊕ A → C × Finset C := Sum.elim
    (fun x => (p x,word G l x)) (fun y => (l y,word G p y))
  have inj : Function.Injective key := by
    rintro (x|x) (y|y) e <;> simp only [key,Sum.elim_inl,Sum.elim_inr, Prod.mk.injEq] at e
    · exact congrArg _ (h.2 x y e.1 e.2)
    · exact (cross fp fl x y e.1 e.2).elim
    · exact (cross fp fl y x e.1.symm e.2.symm).elim
    · exact congrArg _ (h'.2 x y e.1 e.2)
  have sub : univ.image key ⊆ pairs := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    cases v <;> simp [pairs,key,h.1,h'.1]
  have tot := sum_le_sum_of_subset (f:=excess) sub
  rw [budget, sum_image inj.injOn] at tot
  have up := sum_le_sum (s:=univ) (fun z _ => show #(key z).2 ≤ excess (key z) + 2 by
    unfold excess; omega)
  rw [sum_add_distrib, sum_const, card_univ,Fintype.card_sum,G.size,smul_eq_mul,
      Fintype.sum_sum_type] at up
  simp only [key,Sum.elim_inl,Sum.elim_inr] at up tot
  omega
end Plane.OrderSeven
