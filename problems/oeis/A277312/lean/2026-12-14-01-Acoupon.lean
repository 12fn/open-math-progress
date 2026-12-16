import Aind
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def Sep (C : Finset ℕ) (F : ℕ → Finset ℕ) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (F i) (F j)

def Hits (C : Finset ℕ) (F : ℕ → Finset ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ C, ∃ q ∈ s, q ∈ F i

noncomputable def prodWt (s : Finset ℕ) := ∏ q ∈ s, (q:ℝ)⁻¹
noncomputable def subsetSum (s : Finset ℕ) := ∏ q ∈ s, (1+(q:ℝ)⁻¹)

lemma prodWt_nonneg (s : Finset ℕ) : 0 ≤ prodWt s :=
  prod_nonneg fun _ _ => by positivity

lemma subsetSum_nonneg (s : Finset ℕ) : 0 ≤ subsetSum s :=
  prod_nonneg fun _ _ => by positivity

lemma subsetSum_bound {s : Finset ℕ} {L : ℝ} (hs : mass s ≤ L) :
    subsetSum s ≤ Real.exp L := by
  refine le_trans ?_ (Real.exp_le_exp.mpr hs)
  unfold subsetSum mass
  rw [Real.exp_sum]
  apply prod_le_prod (fun _ _ => by positivity)
  intro q _
  rw [one_div,add_comm]
  exact Real.add_one_le_exp _

lemma coupon_one {s : Finset ℕ} {L : ℝ} (hs : mass s ≤ L) :
    (∑ t ∈ s.powerset.erase ∅, prodWt t) ≤
      Real.exp (-Real.exp (-L)) * subsetSum s := by
  have ho := sum_erase_add s.powerset prodWt (a := ∅) (by simp)
  have he : (∑ t ∈ s.powerset, prodWt t) = subsetSum s := (prod_one_add s).symm
  have h0 : prodWt ∅ = 1 := prod_empty
  rw [he,h0] at ho
  have h1 := mul_le_mul_of_nonneg_left (subsetSum_bound hs) (Real.exp_pos (-L)).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at h1
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-Real.exp (-L)))
    (subsetSum_nonneg s)
  rw [Real.exp_neg L] at h2 ⊢
  linarith

lemma coupon_split (A : Finset (Finset ℕ)) (P B : Finset ℕ)
    (h : ∀ s ∈ A, s ⊆ P ∧ ∃ p ∈ s, p ∈ B) :
    (∑ s ∈ A, prodWt s) ≤ (∑ t ∈ (P ∩ B).powerset.erase ∅, prodWt t) *
      ∑ u ∈ A.image (fun s => s \ B), prodWt u := by
  let i := fun s : Finset ℕ => (s ∩ B,s \ B)
  have hu (s : Finset ℕ) : (i s).1 ∪ (i s).2 = s := by
    dsimp [i]
    ext p
    simp only [mem_union,mem_inter,Finset.mem_sdiff]
    tauto
  have hi : Set.InjOn i ↑A := fun s _ t _ he =>
    (hu s).symm.trans ((congrArg (fun a : Finset ℕ × Finset ℕ => a.1 ∪ a.2) he).trans (hu t))
  have hs : A.image i ⊆ ((P ∩ B).powerset.erase ∅) ×ˢ (A.image (fun s => s \ B)) := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,p,hp1,hp2⟩ := h s hs
    exact mem_product.mpr ⟨mem_erase.mpr ⟨nonempty_iff_ne_empty.mp
      ⟨p,mem_inter.mpr ⟨hp1,hp2⟩⟩,mem_powerset.mpr (inter_subset_inter_right hp)⟩,
      mem_image_of_mem _ hs⟩
  let f := fun a : Finset ℕ × Finset ℕ => prodWt a.1 * prodWt a.2
  calc
    _ = ∑ x ∈ A.image i, f x := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro s _
      exact (prod_inter_mul_prod_sdiff s B (fun q => (q:ℝ)⁻¹)).symm
    _ ≤ _ := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg hs (f := f)
        (fun x _ _ => mul_nonneg (prodWt_nonneg _) (prodWt_nonneg _))) ?_
      rw [sum_product,sum_mul]
      apply le_of_eq
      apply sum_congr rfl
      intro t _
      rw [mul_sum]

#print axioms coupon_split

lemma coupon_all {C : Finset ℕ} {F : ℕ → Finset ℕ} {L : ℝ} (hF : Sep C F)
    (hm : ∀ i ∈ C, mass (F i) ≤ L) (A : Finset (Finset ℕ)) (P : Finset ℕ)
    (hA : ∀ s ∈ A, s ⊆ P ∧ Hits C F s) :
    (∑ s ∈ A, prodWt s) ≤ Real.exp (-Real.exp (-L)) ^ C.card * subsetSum P := by
  induction C using Finset.induction_on generalizing A P with
  | empty =>
    simp only [card_empty,pow_zero,one_mul]
    unfold subsetSum
    rw [prod_one_add]
    exact sum_le_sum_of_subset_of_nonneg (fun s hs => mem_powerset.mpr (hA s hs).1)
      fun s _ _ => prodWt_nonneg s
  | @insert i C hi ih =>
    have h1 := coupon_split A P (F i) (fun s hs =>
      ⟨(hA s hs).1,(hA s hs).2 i (mem_insert_self ..)⟩)
    have h2 := coupon_one ((mass_mono (inter_subset_right (s₁ := P))).trans
      (hm i (mem_insert_self ..)))
    have h3 : Sep C F := fun j hj k hk => hF j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    have h4 := ih h3 (fun j hj => hm j (mem_insert_of_mem hj))
      (A.image (fun s => s \ F i)) (P \ F i) (by
        intro x hx
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
        refine ⟨sdiff_subset_sdiff (hA s hs).1 (Subset.refl _),?_⟩
        intro j hj
        obtain ⟨q,hq,hqj⟩ := (hA s hs).2 j (mem_insert_of_mem hj)
        have hd := hF i (mem_insert_self ..) j (mem_insert_of_mem hj)
          (by rintro rfl; contradiction)
        exact ⟨q,Finset.mem_sdiff.mpr ⟨hq,fun hqi => disjoint_left.mp hd hqi hqj⟩,hqj⟩)
    refine h1.trans ((mul_le_mul h2 h4 (sum_nonneg (fun s _ => prodWt_nonneg s))
      (mul_nonneg (Real.exp_pos _).le (subsetSum_nonneg _))).trans ?_)
    rw [card_insert_of_notMem hi,pow_succ']
    have he : subsetSum (P ∩ F i) * subsetSum (P \ F i) = subsetSum P :=
      prod_inter_mul_prod_sdiff .. 
    exact le_of_eq (by rw [← he]; ring)

#print axioms coupon_all

lemma coupon_numbers {C : Finset ℕ} {F : ℕ → Finset ℕ} {L : ℝ} (hF : Sep C F)
    (hm : ∀ i ∈ C, mass (F i) ≤ L) {A : Finset ℕ} {X : ℕ}
    (hA : ∀ m ∈ A, Squarefree m ∧ m ≤ X ∧ Hits C F m.primeFactors) :
    (∑ m ∈ A, (m:ℝ)⁻¹) ≤ Real.exp (-Real.exp (-L)) ^ C.card *
      subsetSum (Nat.primesLE X) := by
  have hi : Set.InjOn Nat.primeFactors ↑A := by
    intro m hm n hn he
    rw [← Nat.prod_primeFactors_of_squarefree (hA m hm).1,
        ← Nat.prod_primeFactors_of_squarefree (hA n hn).1,he]
  have hb := coupon_all hF hm (A.image Nat.primeFactors) (Nat.primesLE X) (by
    intro s hs
    obtain ⟨m,hmem,rfl⟩ := mem_image.mp hs
    obtain ⟨_,hx,hh⟩ := hA m hmem
    exact ⟨fun p hp => Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans hx,Nat.prime_of_mem_primeFactors hp⟩,hh⟩)
  rw [sum_image hi] at hb
  refine le_trans (le_of_eq ?_) hb
  apply sum_congr rfl
  intro m hm
  rw [prodWt,prod_inv_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (hA m hm).1]

lemma subsetSum_size {X : ℕ} (hx : 2 ≤ X) (hl : 1 ≤ Real.log X) :
    subsetSum (Nat.primesLE X) ≤ Real.exp 5 * Real.log X := by
  have h := weight_prod hx (fun p => (p:ℝ)⁻¹) (fun _ => by positivity)
  simp only [sub_self,sum_const_zero,Real.exp_zero,one_mul] at h
  refine h.trans ?_
  rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le

#print axioms coupon_numbers
