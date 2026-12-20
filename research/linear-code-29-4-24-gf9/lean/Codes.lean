import Exclusion
import Distance
noncomputable section
open Finset Module
open scoped Classical
namespace Nine

variable {K : Type} [Field K] [Fintype K] (q : Fintype.card K = 9)
include q
lemma characteristic : CharP K 3 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
  have h := Nat.cast_card_eq_zero K
  rw [q] at h
  have h' : (↑(3:ℕ) : K)^2 = 0 := by norm_num at h ⊢; linear_combination h
  exact eq_zero_of_pow_eq_zero h'

lemma root : ∃ i : K, i^2 = -1 := by
  obtain ⟨w,hw⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Kˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,q] at hw
  have nz : (w:K)^4 ≠ 1 := by
    intro h
    have h' : w^4 = 1 := Units.ext (by simpa using h)
    have := orderOf_dvd_of_pow_eq_one h'
    rw [hw] at this
    contradiction
  have e : (w:K)^8 = 1 := by simpa [q] using FiniteField.pow_card_sub_one_eq_one (w:K) w.ne_zero
  refine ⟨(w:K)^2, ?_⟩
  rw [← pow_mul]
  change (w:K)^4 = -1
  have hd : ((w:K)^4-1)*((w:K)^4+1)=0 := by linear_combination e
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr nz))

def weight {n : ℕ} (x : Fin n → K) := (univ.filter fun j => x j ≠ 0).card

def exactCode (K : Type) [Field K] (n d : ℕ) :=
  ∃ C : Submodule K (Fin n → K), finrank K C = 4 ∧
     (∀ x ∈ C, x ≠ 0 → d ≤ weight x) ∧ (∃ x ∈ C, x ≠ 0 ∧ weight x = d)

theorem code_upper {n : ℕ} (C : Submodule K (Fin n → K)) (hc : finrank K C = 4) :
    ∃ x ∈ C, x ≠ 0 ∧ weight x ≤ 23 + (n-29) := by
  let : CharP K 3 := characteristic q
  let g : Forms K C := fun i =>
    if h : i.val < n then (LinearMap.proj (R:=K) (φ:=fun _ : Fin n => K) ⟨i,h⟩).comp C.subtype
    else 0
  obtain ⟨v,hv,hz⟩ := upper_bound g q hc
  refine ⟨v.val,v.property,fun e => hv (Subtype.ext e),?_⟩
  let S := univ.filter (fun i => v.val i ≠ 0)
  let T := univ.filter (fun i : Fin n => i.val < 29)
  have le : (S ∩ T).card ≤ (univ \ zeros g v).card := by
    apply card_le_card_of_injOn (fun j : Fin n => (⟨j.val%29,Nat.mod_lt _ (by decide)⟩ : I))
    · intro j hj
      obtain ⟨a,b⟩ := mem_inter.mp hj
      have nj := (mem_filter.mp a).2
      have lt := (mem_filter.mp b).2
      simp [g,Nat.mod_eq_of_lt lt,j.isLt,nj]
    · intro j hj k hk e
      have a := (mem_filter.mp (mem_inter.mp hj).2).2
      have b := (mem_filter.mp (mem_inter.mp hk).2).2
      apply Fin.ext
      simpa only [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using congrArg Fin.val e
  have le' : (S \ T).card ≤ n-29 := by
    apply le_trans _ (le_of_eq (card_range (n-29)))
    apply card_le_card_of_injOn (fun j : Fin n => j.val - 29)
    · intro j hj
      have := (mem_sdiff.mp hj).2
      simp [T] at this
      exact mem_range.mpr (by change j.val - 29 < n - 29; omega)
    · intro j hj k hk e
      have a := (mem_sdiff.mp hj).2
      have b := (mem_sdiff.mp hk).2
      simp [T] at a b
      apply Fin.ext
      change j.val - 29 = k.val - 29 at e
      omega
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
  rw [card_sdiff,inter_comm] at le'
  change S.card ≤ _
  omega

omit q in
lemma counted {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = (l.map fun a => if p a then 1 else (0:ℕ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.countP_cons,ih,add_comm]
end Nine
