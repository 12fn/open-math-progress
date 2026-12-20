import Codes
noncomputable section
open Finset Module Witness
open scoped Classical
namespace Nine

variable {K : Type} [Field K] [Fintype K] (q : Fintype.card K = 9)

abbrev Msg (K : Type) := K × K × K × K

def encode {n : ℕ} (i : K) (cols : Fin n → Witness.Quad) : Msg K →ₗ[K] (Fin n → K) where
  toFun x j := Witness.value i x.1 x.2.1 x.2.2.1 x.2.2.2 (cols j)
  map_add' x y := by ext j; simp [value]; ring
  map_smul' r x := by ext j; simp [value]; ring

include q
lemma attain {n : ℕ} (hn : 29 ≤ n) (cols : Fin n → Quad)
    (sub : (List.ofFn cols).Sublist Witness.columns) : exactCode K n (n-6) := by
  let : CharP K 3 := characteristic q
  obtain ⟨i,hi⟩ := root q
  have lb (x : Msg K) (nx : x ≠ 0) : n-6 ≤ weight (encode i cols x) := by
    rcases x with ⟨a,b,c,d⟩
    have ne : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0) := by
      rintro ⟨rfl,rfl,rfl,rfl⟩
      exact nx rfl
    let p (u : Quad) := decide (value i a b c d u = 0)
    have cnt : (List.ofFn cols).countP p ≤ 6 := sub.countP_le.trans (Witness.distance hi q a b c d ne)
    rw [counted,List.map_ofFn,List.sum_ofFn] at cnt
    have eq : ((univ : Finset (Fin n)).filter
        (fun j => encode i cols (a,b,c,d) j = 0)).card ≤ 6 := by
      rw [Finset.card_filter]
      refine le_trans (le_of_eq (sum_congr rfl ?_)) cnt
      intro j _
      by_cases e : value i a b c d (cols j) = 0 <;> simp [p,encode,e]
    have e := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun j => encode i cols (a,b,c,d) j = 0)
    rw [card_univ,Fintype.card_fin] at e
    change n-6 ≤ (univ.filter fun j => ¬encode i cols (a,b,c,d) j = 0).card
    omega
  have inj : Function.Injective (encode i cols) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    by_contra nx
    have h := lb x nx
    simp [hx,weight] at h
    omega
  let C := LinearMap.range (encode i cols)
  have dim : finrank K C = 4 := by
    unfold C
    rw [LinearMap.finrank_range_of_inj inj]
    simp [Msg,finrank_prod]
  have minw (v : Fin n → K) (hv : v ∈ C) (nv : v ≠ 0) : n-6 ≤ weight v := by
    obtain ⟨x,rfl⟩ := hv
    apply lb
    intro e
    exact nv (by rw [e,map_zero])
  obtain ⟨v,hv,nv,w⟩ := code_upper q C dim
  exact ⟨C,dim,minw,v,hv,nv,by have := minw v hv nv; omega⟩

theorem length29 : exactCode K 29 23 := by
  let cols (j : Fin 29) := columns.get ⟨j.val,by rw [Witness.length30]; omega⟩
  apply attain q (by decide : 29 ≤ 29) cols
  exact List.take_sublist 29 columns

theorem length30 : exactCode K 30 24 := by
  let cols (j : Fin 30) := columns.get ⟨j.val,by rw [Witness.length30]; omega⟩
  apply attain q (by decide : 29 ≤ 30) cols
  exact List.Sublist.refl columns

theorem exact_bounds :
    IsGreatest {d | exactCode K 29 d} 23 ∧ IsLeast {n | exactCode K n 24} 30 := by
  refine ⟨⟨length29 q,?_⟩,⟨length30 q,?_⟩⟩
  · rintro d ⟨C,dim,hw,_⟩
    obtain ⟨x,hx,nx,h⟩ := code_upper q C dim
    exact (hw x hx nx).trans h
  · rintro n ⟨C,dim,hw,_⟩
    obtain ⟨x,hx,nx,h⟩ := code_upper q C dim
    have := hw x hx nx
    omega

theorem no_29_4_24 : ¬exactCode K 29 24 := by
  intro e
  have h : 24 ≤ 23 := (exact_bounds q).1.2 e
  omega

#print Nine.weight
#print Nine.exactCode
#check @exact_bounds
#print axioms Nine.exact_bounds
#print axioms Nine.no_29_4_24
end Nine
