import Mixed
import O29Data
open Orbit Finset
namespace O29
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
abbrev X := Fin 28
abbrev S := Fin 29
abbrev A := Fin (5*28+4)
abbrev I := Fin 10

def rot (x : X) : A ≃ A where
  toFun a := ⟨pos 28 x a, by unfold pos; split <;> omega⟩
  invFun a := ⟨if a.val < 5*28 then (a.val+5*x.val)%(5*28) else a.val, by split <;> omega⟩
  left_inv a := by apply Fin.ext; simp only [pos]; split_ifs <;> omega
  right_inv a := by apply Fin.ext; simp only [pos]; split_ifs <;> omega

def add (x : X) : S ≃ S where
  toFun b := ⟨letter 28 x b, by unfold letter; split <;> omega⟩
  invFun b := ⟨if b.val < 28 then (28-x.val+b.val)%28 else 28, by split <;> omega⟩
  left_inv b := by apply Fin.ext; simp only [letter]; split_ifs <;> omega
  right_inv b := by apply Fin.ext; simp only [letter]; split_ifs <;> omega

lemma poscomp (x y : X) (a : A) : rot (y-x) (rot x a) = rot y a := by
  apply Fin.ext
  change pos 28 (y-x).val (pos 28 x a) = pos 28 y a
  simp only [pos,Fin.val_sub]
  split_ifs <;> omega

lemma labcomp (x y : X) (b : S) : add x (add (y-x) b) = add y b := by
  apply Fin.ext
  change letter 28 x (letter 28 (y-x).val b) = letter 28 y b
  simp only [letter,Fin.val_sub]
  split_ifs <;> omega

def base (L : List Nat) (i : I) (a : A) : S :=
  ⟨digit L 28 i a, Nat.mod_lt _ (by decide)⟩
def word (L : List Nat) (i : I) (x : X) (a : A) := add x (base L i (rot x a))

theorem sufficient (L : List Nat) (h : testAll (trial L 28) 10 = true) :
    hasSize 29 (5*29-1) 4 (5*29) := by
  have rows (i : I) (s : S) : occ (base L i) s = 4 ∨ occ (base L i) s = 5 := by
    have v := testAll_spec _ _ ((Bool.and_eq_true _ _).mp (testAll_spec _ _ h i)).1 s
    simpa [occ,base,Fin.ext_iff,← total_spec] using v
  have pairs (i j : I) (z : X)
      (ne : ¬ (i.val=j.val ∧ (z.val=0 ∨ 5≤i.val))) :
      (∑ a, if base L i a = word L j z a then 1 else 0) = 4 := by
    have v := testAll_spec _ _ (testAll_spec _ _
      ((Bool.and_eq_true _ _).mp (testAll_spec _ _ h i)).2 j) z
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,ne,false_or] at v
    simp only [Fin.ext_iff,word,base]
    change (∑ a : A, if digit L 28 i a = letter 28 z (digit L 28 j (pos 28 z a)) then 1 else 0) = 4
    simpa [← total_spec] using v
  let layer : Fin (5*29) → I := fun i =>
    ⟨if i.val < 5*28 then i.val/28 else 5+(i.val-5*28), by split <;> omega⟩
  let pt : Fin (5*29) → X := fun i => ⟨i.val%28, by omega⟩
  refine ⟨fun i => word L (layer i) (pt i),?_,?_⟩
  · intro i j hij
    have v := pairs (layer i) (layer j) (pt j-pt i) (by
      simp only [layer,pt,Fin.val_sub,Fin.ext_iff] at *
      split_ifs <;> omega)
    rw [← (rot (pt i)).sum_comp] at v
    simp only [word,poscomp] at v ⊢
    apply le_of_eq
    convert v using 2
    rename_i a _
    have e := labcomp (pt i) (pt j) (base L (layer j) (rot (pt j) a))
    simp only [← e, Equiv.apply_eq_iff_eq]
  · intro i s
    have e : occ (word L (layer i) (pt i)) s =
        occ (base L (layer i)) ((add (pt i)).symm s) := by
      unfold occ
      rw [← (rot (pt i)).sum_comp (fun a => if base L (layer i) a = (add (pt i)).symm s then 1 else 0)]
      simp only [word,← Equiv.eq_symm_apply]
    rw [e]
    exact rows _ _

theorem optimal29 : IsGreatest {m | hasSize 29 (5*29-1) 4 m} (5*29) := by
  refine ⟨sufficient L ?_, ?_⟩
  · simp [testAll,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  · intro m hm
    obtain ⟨C,h,_⟩ := hm
    exact upperFive (q:=29) (by decide) C h
#print axioms optimal29
end O29
