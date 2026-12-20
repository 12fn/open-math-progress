import Local
noncomputable section
open Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace Nine
variable {K V : Type} [Field K] [Fintype K] [CharP K 3] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Fintype V]
variable (q : Fintype.card K = 9) (g : Forms K V)
variable (small : ∀ x : V, x ≠ 0 → (zeros g x).card ≤ 5) (dim : finrank K V = 4)

def invariantDir (u : V) := ∀ (v : V) (r : K), powerSum g (v+r • u) = powerSum g v

def projectTo (u : V) (i : I) (hi : g i u ≠ 0) (v : V) : U g i :=
  ⟨v+(-(g i v)/g i u) • u, (inU g).mpr (by
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hi,add_neg_cancel])⟩

lemma undo (u : V) (i : I) (hi : g i u ≠ 0) (v : U g i) (r : K) :
    projectTo g u i hi (v.val + r • u) = v := by
  apply Subtype.ext
  have hv := (inU g).mp v.property
  simp only [projectTo,map_add,map_smul,smul_eq_mul,hv,zero_add]
  rw [neg_div,mul_div_cancel_right₀ _ hi,neg_smul,add_neg_cancel_right]

lemma same_signs (u : V) (inv : invariantDir g u) (i j : I)
    (hi : g i u ≠ 0) (hj : g j u ≠ 0) (a : K) : signs g i a = signs g j a := by
  let e : U g i ≃ U g j :=
    ⟨fun v => projectTo g u j hj v,fun v => projectTo g u i hi v,
      fun v => undo g u i hi v _,fun v => undo g u j hj v _⟩
  unfold signs signCount
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro x _
  have h : powerSum (localForms g j) (e x) = powerSum (localForms g i) x :=
    inv x (-(g j x)/g j u)
  simp [h]

include q small dim
lemma no_dir (u : V) (nu : u ≠ 0) (inv : invariantDir g u) : False := by
  obtain ⟨x,hx⟩ := not_all q g small dim
  have sub : goodSet g ⊆ zeros g u := by
    intro i hi
    rw [mem_zeros]
    by_contra h
    have z := (mem_filter.mp hi).2 _ ((inU g).mp (projectTo g u i h x).property)
    exact hx ((inv x _).symm.trans z)
  have h5 := five q g small dim
  have he := card_le_card sub
  have hz := small u nu
  have hc : (goodSet g).card = 5 := by omega
  have eq := eq_of_subset_of_card_le sub (by omega)
  let R := univ \ goodSet g
  have cr : R.card = 24 := by simp [R,card_sdiff_of_subset (subset_univ _),hc,I]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < R.card by omega)
  have bad (i : I) (hi : i ∈ R) : ¬good g i := by
    simpa [goodSet] using (mem_sdiff.mp hi).2
  have out (i : I) (hi : i ∈ R) : g i u ≠ 0 := by
    have := (mem_sdiff.mp hi).2
    rwa [eq,mem_zeros] at this
  have same (i : I) (hi : i ∈ R) :
      freq g {i} 1 = freq g {j} 1 ∧ freq g {i} 2 = freq g {j} 2 := by
    have h1 := same_signs g u inv i j (out i hi) (out j hj) 1
    have h2 := same_signs g u inv i j (out i hi) (out j hj) (-1)
    have u1 := local_eq q g small dim i
    have u2 := local_eq q g small dim j
    have v1 := sign_eq q g small dim i
    have v2 := sign_eq q g small dim j
    omega
  have yes (i : I) (hi : i ∈ goodSet g) : freq g {i} 1 = 0 ∧ freq g {i} 2 = 224 :=
    ((dichotomy q g small dim i).resolve_right fun z => z.1 (mem_filter.mp hi).2).2
  obtain ⟨h0,h1,h2⟩ := global_eq q g small dim
  rw [← sum_add_sum_compl (goodSet g),show (goodSet g)ᶜ=R from rfl,sum_congr rfl (fun i hi => (yes i hi).1),
    sum_congr (s₁:=R) rfl (fun i hi => (same i hi).1),sum_const,sum_const,hc,cr] at h1
  rw [← sum_add_sum_compl (goodSet g),show (goodSet g)ᶜ=R from rfl,sum_congr rfl (fun i hi => (yes i hi).2),
    sum_congr (s₁:=R) rfl (fun i hi => (same i hi).2),sum_const,sum_const,hc,cr] at h2
  simp only [smul_eq_mul] at h1 h2
  have hv := ((dichotomy q g small dim j).resolve_left (fun z => bad j hj z.1)).2
  have hh := local_eq q g small dim j
  omega
#print axioms no_dir
end Nine
