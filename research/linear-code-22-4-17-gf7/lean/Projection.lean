import Witness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.BigOperators

namespace Seven
open Finset Module

def zeros {n : ℕ} (x : Words n) : ℕ := ∑ j, if x j = 0 then 1 else 0

lemma weight_zeros {n : ℕ} (x : Words n) : weight x + zeros x = n := by
  have h := card_filter_add_card_filter_not (s := univ) (fun j => x j = 0)
  unfold zeros weight
  rw [sum_boole, Nat.cast_id, add_comm, h]
  simp

def Good (C : Submodule F (Words 22)) :=
  ∀ w : C, w ≠ 0 → 17 ≤ weight w.val

lemma entry (a b : F) :
    (if b = 0 then 1 else 0 : ℕ) + (∑ t : F, if a + t*b = 0 then 1 else 0 : ℕ)
    = 1 + 7 * (if a = 0 ∧ b = 0 then 1 else 0 : ℕ) := by
  by_cases h : b = 0
  · by_cases ha : a = 0 <;> simp [h, ha, F, ZMod.card]
  · have e (t : F) : a + t*b = 0 ↔ t = -a/b := by
      rw [eq_div_iff h, add_comm, add_eq_zero_iff_eq_neg]
    simp [e, h]

lemma common {C : Submodule F (Words 22)} (h : Good C) (x y : C)
    (hy : y ≠ 0) (hxy : ∀ t : F, x + t • y ≠ 0) :
    (univ.filter fun j => x.val j = 0 ∧ y.val j = 0).card ≤ 2 := by
  have hz (z : C) (hn : z ≠ 0) : zeros z.val ≤ 5 := by
    have := weight_zeros z.val
    have := h z hn
    omega
  have hi : zeros y.val + (∑ t : F, zeros (x+t • y).val) ≤ 40 := by
    have hs : (∑ t : F, zeros (x+t • y).val) ≤ ∑ _ : F, (5 : ℕ) :=
      sum_le_sum fun t _ => hz _ (hxy t)
    have hval : (∑ _ : F, (5 : ℕ)) = 35 := by simp [F, ZMod.card]
    rw [hval] at hs
    have := hz y hy
    omega
  unfold zeros at hi
  rw [sum_comm (f := fun (t : F) (j : Fin 22) =>
        if (x+t • y).val j = 0 then (1 : ℕ) else 0),
      ← sum_add_distrib] at hi
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, entry, sum_add_distrib, ← mul_sum] at hi
  simp [sum_boole] at hi
  omega

def triple (C : Submodule F (Words 22)) (i : Fin 3 ↪ Fin 22) : C →ₗ[F] Words 3 where
  toFun x j := x.val (i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem three {C : Submodule F (Words 22)} (hd : finrank F C = 4) (h : Good C)
    (i : Fin 3 ↪ Fin 22) :
    Function.Surjective (triple C i) ∧ finrank F (triple C i).ker = 1 := by
  let f := triple C i
  have e := f.finrank_range_add_finrank_ker
  have dim : finrank F (Words 3) = 3 := by rw [finrank_pi, Fintype.card_fin]
  have r := f.range.finrank_le
  rw [dim] at r
  rw [hd] at e
  have : Nontrivial f.ker := finrank_pos_iff.mp (by omega : 0 < finrank F f.ker)
  obtain ⟨y, hy⟩ := exists_ne (0 : f.ker)
  have bound : finrank F f.ker ≤ 1 := by
    rw [finrank_le_one_iff]
    refine ⟨y, fun x => ?_⟩
    by_contra hn
    have hxy : ∀ t : F, x.val + t • y.val ≠ 0 := by
      intro t ht
      apply hn
      refine ⟨-t, Subtype.ext ?_⟩
      change (-t) • y.val = x.val
      exact (neg_smul t y.val).trans (eq_neg_of_add_eq_zero_left ht).symm
    have c := common h x.val y.val (fun h0 => hy (Subtype.ext h0)) hxy
    have hs : univ.image i ⊆ univ.filter (fun j =>
        x.val.val j = 0 ∧ y.val.val j = 0) := by
      intro j hj
      obtain ⟨k,_,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,
        congrFun (LinearMap.mem_ker.mp x.property) k,
        congrFun (LinearMap.mem_ker.mp y.property) k⟩
    have q := card_le_card hs
    rw [card_image_of_injective _ i.injective, card_univ, Fintype.card_fin] at q
    omega
  change Function.Surjective f ∧ finrank F f.ker = 1
  exact ⟨LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega)), by omega⟩


-- P, Q are the leading two columns. Each remaining column has entries u,v,y,x.
def Lift (u v y x : Words 20) : Prop :=
  ∀ a b c d : F, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
    (if d = 0 then 1 else 0 : ℕ) + (if c = 0 then 1 else 0 : ℕ) +
    zeros (a • u + b • v + c • y + d • x) ≤ 5

def tail (z : Words 22) : Words 20 := fun i => z i.succ.succ

lemma first_two (z : Words 22) :
    zeros z = (if z 0 = 0 then 1 else 0 : ℕ) + (if z 1 = 0 then 1 else 0 : ℕ)
      + zeros (tail z) := by
  unfold zeros
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  rfl

theorem toLift {C : Submodule F (Words 22)} (hd : finrank F C = 4) (h : Good C) :
    ∃ u v y x, Lift u v y x := by
  let i : Fin 3 ↪ Fin 22 := ⟨fun j => ⟨j.val, by omega⟩, by
    intro a b he
    exact Fin.ext (congrArg (fun j : Fin 22 => j.val) he)⟩
  obtain ⟨onto, dim⟩ := three hd h i
  have : Nontrivial (triple C i).ker := finrank_pos_iff.mp (by omega :
    0 < finrank F (triple C i).ker)
  obtain ⟨U,hU⟩ := exists_ne (0 : (triple C i).ker)
  let u := U.val
  have hu : triple C i u = 0 := LinearMap.mem_ker.mp U.property
  let e (k : Fin 3) : Words 3 := fun j => if j = k then 1 else 0
  obtain ⟨v,hv⟩ := onto (e 2)
  obtain ⟨y,hy⟩ := onto (e 1)
  obtain ⟨x,hx⟩ := onto (e 0)
  refine ⟨tail u.val,tail v.val,tail y.val,tail x.val, ?_⟩
  intro a b c d hn
  let z := a • u + b • v + c • y + d • x
  have tr : triple C i z = b • e 2 + c • e 1 + d • e 0 := by
    simp only [z, map_add, map_smul, hu, hv, hy, hx, smul_zero, zero_add]
  have p : z.val 0 = d := by
    have he := congrFun tr 0
    simp [e] at he
    exact he
  have q : z.val 1 = c := by
    have he := congrFun tr 1
    simp [e] at he
    exact he
  have r : z.val 2 = b := by
    have he := congrFun tr 2
    simp [e] at he
    exact he
  have ne : z ≠ 0 := by
    intro hz
    rw [hz] at p q r
    have hd0 : d = 0 := p.symm
    have hc0 : c = 0 := q.symm
    have hb0 : b = 0 := r.symm
    have ha : a ≠ 0 := by simpa [hd0,hc0,hb0] using hn
    have he : a • u = 0 := by simpa [z,hd0,hc0,hb0] using hz
    exact hU (Subtype.ext ((smul_eq_zero.mp he).resolve_left ha))
  have cnt := weight_zeros z.val
  have zz : zeros z.val ≤ 5 := by have := h z ne; omega
  rw [first_two, p, q] at zz
  exact zz


def pad {n : ℕ} (C : Submodule F (Words n)) : C →ₗ[F] Words 22 where
  toFun z j := if h : j.val < n then z.val ⟨j.val,h⟩ else 0
  map_add' x y := by funext j; by_cases h : j.val < n <;> simp [h]
  map_smul' a x := by funext j; by_cases h : j.val < n <;> simp [h]

lemma pad_at {n : ℕ} (hn : n ≤ 22) {C : Submodule F (Words n)} (z : C) (i : Fin n) :
    pad C z (Fin.castLE hn i) = z.val i := by simp [pad]

-- The finite premise here is established outside Lean.
def NoLift : Prop := ¬ ∃ u v y x, Lift u v y x

theorem exclusion (certificate : NoLift) {n d : ℕ} (hn : n ≤ 22) (hd : 17 ≤ d) :
    ¬ HasCode n d := by
  rintro ⟨C,dim,h,_⟩
  have inj : Function.Injective (pad C) := by
    intro v w he
    apply Subtype.ext
    funext i
    rw [← pad_at hn, ← pad_at hn w, he]
  apply certificate
  apply toLift (C := (pad C).range) ((LinearMap.finrank_range_of_inj inj).trans dim)
  intro z hz
  have hne : z.val ≠ 0 := fun eq => hz (Subtype.ext eq)
  obtain ⟨v,hv⟩ := LinearMap.mem_range.mp z.property
  rw [← hv] at hne ⊢
  have ne : v.val ≠ 0 := by
    intro e
    have h0 : v = 0 := Subtype.ext e
    exact hne (by rw [h0, map_zero])
  apply (hd.trans (h v.val v.property ne)).trans
  unfold weight
  refine card_le_card_of_injOn (Fin.castLE hn) ?_ (Fin.castLE_injective hn).injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, by rw [pad_at]; exact (mem_filter.mp hi).2⟩

theorem answer (certificate : NoLift) :
    IsLeast {n | HasCode n 17} 23 ∧ IsGreatest {d | HasCode 22 d} 16 := by
  refine ⟨⟨length23, ?_⟩, ⟨length22, ?_⟩⟩
  · intro n h
    by_contra hn
    exact exclusion certificate (by omega : n ≤ 22) le_rfl h
  · intro d h
    by_contra hd
    exact exclusion certificate le_rfl (by omega : 17 ≤ d) h

#print axioms three
#print axioms toLift
#print axioms answer
end Seven
