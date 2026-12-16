import Jweight
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def rowsList (Y : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | j+1 => (Icc 1 Y).biUnion fun d => (rowsList Y j).image (List.cons d)

lemma rowsList_mem {Y j : ℕ} {l : List ℕ} :
    l ∈ rowsList Y j ↔ l.length = j ∧ ∀ d ∈ l, d ∈ Icc 1 Y := by
  induction j generalizing l with
  | zero => cases l <;> simp [rowsList]
  | succ j ih =>
    cases l with
    | nil => simp [rowsList]
    | cons a l =>
      rw [rowsList,mem_biUnion,List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨d,hd,hm⟩
        obtain ⟨l',hl',he⟩ := mem_image.mp hm
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        exact ⟨(ih.mp hl').1,List.forall_mem_cons.mpr ⟨hd,(ih.mp hl').2⟩⟩
      · rintro ⟨hl,hm⟩
        obtain ⟨ha,hh⟩ := List.forall_mem_cons.mp hm
        exact ⟨a,ha,mem_image_of_mem _ (ih.mpr ⟨hl,hh⟩)⟩

lemma row_product_pos {Y j : ℕ} {l : List ℕ} (hl : l ∈ rowsList Y j) :
    0 < l.prod := by
  have hh := (rowsList_mem.mp hl).2
  exact Nat.pos_of_ne_zero (by
    rw [Ne, List.prod_eq_zero_iff]
    exact fun he => by have := (mem_Icc.mp (hh _ he)).1; omega)

lemma rowsList_weight (Y j : ℕ) :
    ∑ l ∈ rowsList Y j, binaryMass l.prod ≤ ((1+Real.log Y)^2)^j := by
  induction j with
  | zero => simp [rowsList,binaryMass]
  | succ j ih =>
    have hd : (↑(Icc 1 Y) : Set ℕ).PairwiseDisjoint (fun d => (rowsList Y j).image (List.cons d)) := by
      intro a ha b hb hne
      apply disjoint_left.mpr
      intro l h1 h2
      obtain ⟨x,_,hx⟩ := mem_image.mp h1
      obtain ⟨y,_,hy⟩ := mem_image.mp h2
      exact hne (List.cons.inj (hx.trans hy.symm)).1
    rw [rowsList,sum_biUnion hd,pow_succ']
    refine le_trans ?_ (mul_le_mul (binary_sum Y) ih
      (sum_nonneg fun _ _ => binary_nn _) (sq_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun d hd => ?_
    rw [sum_image (fun _ _ _ _ he => (List.cons.inj he).2),mul_sum]
    exact sum_le_sum fun l hl => binary_mul (mem_Icc.mp hd).1 (row_product_pos hl)
#print axioms rowsList_weight

end OMA.A277312
