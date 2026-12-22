import LiftData
import Mixed
open Finset
namespace Lift

def rot (x : Fin 31) : Fin 154 ≃ Fin 154 where
  toFun a := ⟨idx x a, by unfold idx; split <;> omega⟩
  invFun a := ⟨if a.val < 31 then (a.val+x.val)%31 else a.val, by split <;> omega⟩
  left_inv a := by
    apply Fin.ext
    simp only [idx]
    split_ifs <;> omega
  right_inv a := by
    apply Fin.ext
    simp only [idx]
    split_ifs <;> omega

lemma comp (x y : Fin 31) (a : Fin 154) : rot (y-x) (rot x a) = rot y a := by
  apply Fin.ext
  change idx (y-x).val (idx x a) = idx y a
  simp only [Fin.val_sub, idx]
  split_ifs <;> omega

def base (L : List ℕ) (i : Fin 5) (a : Fin 154) : Fin 31 :=
  ⟨elem L i a, Nat.mod_lt _ (by decide)⟩
def word (L : List ℕ) (i : Fin 5) (x : Fin 31) (a : Fin 154) : Fin 31 :=
  x + base L i (rot x a)

theorem meetings (L : List ℕ) (ok : testAll (trial L) 5 = true)
    (i j : Fin 5) (x y : Fin 31) (ne : ¬ (i = j ∧ x = y)) :
    (∑ a, if word L i x a = word L j y a then 1 else 0) = 4 := by
  have dist (i j : Fin 5) (z : Fin 31) (ne : ¬ (i.val=j.val ∧ z.val=0)) :
      (∑ a, if base L i a = word L j z a then 1 else 0) = 4 := by
    have h := testAll_spec _ _ (testAll_spec _ _
      ((Bool.and_eq_true _ _).mp (testAll_spec _ _ ok i)).2 j) z
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ne, false_or] at h
    simp only [Fin.ext_iff,word,Fin.val_add,base]
    change (∑ a : Fin 154, if elem L i a = (z.val + elem L j (idx z a)) % 31 then 1 else 0) = 4
    simpa [← total_spec] using h
  have h := dist i j (y-x) (by
    simp only [Fin.val_sub,Fin.ext_iff] at *
    omega)
  rw [← (rot x).sum_comp] at h
  simp only [word,comp] at h ⊢
  convert h using 2
  rename_i a _
  simp only [Fin.ext_iff, Fin.val_add, Fin.val_sub]
  split_ifs <;> first | rfl | omega

theorem frequency (L : List ℕ) (ok : testAll (trial L) 5 = true)
    (i : Fin 5) (x s : Fin 31) :
    occ (word L i x) s = 4 ∨ occ (word L i x) s = 5 := by
  have h := testAll_spec _ _ ((Bool.and_eq_true _ _).mp
    (testAll_spec _ _ ok i)).1 (s-x)
  have a : occ (base L i) (s-x) = 4 ∨ occ (base L i) (s-x) = 5 := by
    simpa [occ, Fin.ext_iff, base, ← total_spec] using h
  have e : occ (word L i x) s = occ (base L i) (s-x) := by
    unfold occ
    rw [← (rot x).sum_comp (fun a => if base L i a = s-x then 1 else 0)]
    apply sum_congr rfl
    intro t _
    simp only [word, Fin.ext_iff, Fin.val_add, Fin.val_sub]
    split_ifs <;> first | rfl | omega
  rw [e]
  exact a
theorem lift (L : List ℕ) (ok : testAll (trial L) 5 = true) : hasSize 31 154 4 155 := by
  let layer : Fin 155 → Fin 5 := fun i => ⟨i.val/31, by omega⟩
  let pt : Fin 155 → Fin 31 := fun i => ⟨i.val%31, by omega⟩
  refine ⟨fun i => word L (layer i) (pt i), ?_, ?_⟩
  · intro i j hij
    exact le_of_eq (meetings L ok (layer i) (layer j) (pt i) (pt j) (by
      simp only [layer,pt,Fin.ext_iff] at *
      omega))
  · intro i s
    exact frequency L ok (layer i) (pt i) s
end Lift
