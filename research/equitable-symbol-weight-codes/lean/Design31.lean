import Lift
import BlockData
namespace D31
open Lift Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

abbrev I := Fin 5
abbrev X := Fin 31
abbrev A := Fin 154

def GBTD (C : I → X → A → X) : Prop :=
  (∀ (a : A) (r : X), (∑ i, ∑ x, if C i x a = r then 1 else 0) = 5) ∧
  (∀ (i : I) (x r : X), occ (C i x) r = 4 ∨ occ (C i x) r = 5) ∧
  (∀ (i j : I) (x y : X), ¬(i=j ∧ x=y) →
    (∑ a, if C i x a = C j y a then 1 else 0) = 4) ∧
  (∀ (a b : A) (r s : X), (∀ i x, C i x a = r ↔ C i x b = s) → a=b ∧ r=s)

def shift (r : X) : X ≃ X where
  toFun x := x+r
  invFun y := y-r
  left_inv := by intro x; apply Fin.ext; simp only [Fin.val_add,Fin.val_sub]; omega
  right_inv := by intro x; apply Fin.ext; simp only [Fin.val_add,Fin.val_sub]; omega

lemma translate (a : A) (r : X) (i : I) (x : X) :
    word L i x a = r ↔ marked i (x-r).val (rot r a) = true := by
  have hh := congrArg Fin.val (comp r x a)
  change idx (x-r : X).val (rot r a) = idx x a at hh
  simp only [marked,beq_iff_eq,hh,word,Fin.ext_iff,Fin.val_add,base]
  simp only [Fin.val_sub]
  change (x.val + elem L i (idx x a))%31 = r.val ↔ _
  omega

lemma observed (a : A) : population a = 5 ∧ signat a = stored[a.val]! := by
  have h := testAll_spec _ _ (testAll_spec _ _ valOK ⟨a.val/11, by omega⟩) ⟨a.val%11, by omega⟩
  change validate (11*(a.val/11) + a.val%11) = true at h
  rw [show 11*(a.val/11)+a.val%11=a.val by omega] at h
  simpa only [validate,Bool.and_eq_true,beq_iff_eq] using h

lemma sizeBase (a : A) : (∑ i : I, ∑ x : X, if marked i x a then 1 else 0) = 5 := by
  have h := (observed a).1
  simpa only [population, beq_iff_eq, ← total_spec] using h

lemma size (a : A) (r : X) :
    (∑ i, ∑ x, if word L i x a = r then 1 else 0) = 5 := by
  refine Eq.trans ?_ (sizeBase (rot r a))
  apply sum_congr rfl
  intro i _
  rw [← (shift r).sum_comp (fun x => if word L i x a = r then 1 else 0)]
  apply sum_congr rfl
  intro x _
  have e : (shift r x - r) = x := (shift r).left_inv x
  simp only [translate,e]

lemma sumMod {α : Type} (s : Finset α) (p q : α → ℕ)
    (h : ∀ x, p x % 31 = q x % 31) :
    (∑ x ∈ s, p x)%31 = (∑ x ∈ s, q x)%31 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert x s hn ih =>
    rw [sum_insert hn, sum_insert hn, Nat.add_mod, h, ih, ← Nat.add_mod]

lemma moved (a b : A) (z : X)
    (same : ∀ (i : I) (x : X), marked i x a = true ↔ marked i (shift z x) b = true) :
    raw b.val % 31 = (raw a.val + 5*z.val)%31 := by
  rw [← sizeBase a]
  simp only [raw, ← total_spec, sum_mul, ← sum_add_distrib]
  apply sumMod
  intro i
  rw [← (shift z).sum_comp (fun x => if marked i x b then x.val else 0)]
  apply sumMod
  intro x
  simp only [← same i x]
  change (if marked i x a then (x+z).val else 0) % 31 = _
  split_ifs <;> simp [Fin.val_add]

lemma separate (a b : A) (z : X)
    (same : ∀ (i : I) (x : X), marked i x a = true ↔ marked i (shift z x) b = true) :
    a=b ∧ z.val=0 := by
  have mv := moved a b z same
  have equal : signat a = signat b := by
    simp only [signat, ← total_spec]
    apply sum_congr rfl
    intro i _
    rw [← (shift z).sum_comp (fun x => if marked i x b then 2^(31*i.val + (5*x.val+31-raw b%31)%31) else 0)]
    apply sum_congr rfl
    intro x _
    have h : (5*x.val+31-raw a%31)%31 = (5*(shift z x).val+31-raw b%31)%31 := by
      change _ = (5*(x+z).val+31-raw b%31)%31
      rw [Fin.val_add]
      omega
    simp only [← same i x,h]
  rw [(observed a).2, (observed b).2, getElem!_pos stored a.val (show a.val < stored.length from a.isLt), getElem!_pos stored b.val (show b.val < stored.length from b.isLt)] at equal
  have ab : a=b := Fin.ext (uniqOK.getElem_inj_iff.mp equal)
  subst b
  exact ⟨rfl,by omega⟩

theorem design31 : GBTD (word L) := by
  have chk : testAll (trial L) 5 = true := by simp [testAll,row0,row1,row2,row3,row4]
  refine ⟨size,frequency L chk,meetings L chk,?_⟩
  intro a b r s h
  have e := separate (rot r a) (rot s b) (r-s) (by
    intro i x
    have eq := h i (x+r)
    rw [translate, translate] at eq
    have e1 : x+r-r=x := (shift r).left_inv x
    have e2 : x+r-s=shift (r-s) x := by
      change _ = x+(r-s)
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_sub]
      omega
    rw [e1,e2] at eq
    exact eq)
  have rs : r=s := by
    have hz := e.2
    rw [Fin.val_sub] at hz
    apply Fin.ext
    omega
  subst s
  exact ⟨(rot r).injective e.1,rfl⟩
#print axioms design31
end D31
