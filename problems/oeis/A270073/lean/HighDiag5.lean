import HighCorr5
namespace FourSquareRefinement.High
open Polynomial Finset Moment
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}

variable {α : Type*} [Fintype α] [DecidableEq α]
noncomputable def diagonals (β : Type) [Fintype β] [DecidableEq β] (n : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :=
  (univ : Finset ((β → Fin n) × (Fin n → α))).image (fun t => t.2 ∘ t.1)

variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {n : ℕ}
omit [Nonempty β] in
lemma diag_card : (diagonals β n α).card≤n^(Fintype.card β)*(Fintype.card α)^n := by
  unfold diagonals
  exact card_image_le.trans (by simp)

lemma small_range (a : β → α) (ha : (univ.image a).card≤n) :
    a ∈ diagonals β n α := by
  let S := univ.image a
  let f : β → S := fun i => ⟨a i,mem_image_of_mem a (mem_univ i)⟩
  have h : Fintype.card S≤Fintype.card (Fin n) := by rw [Fintype.card_fin,Fintype.card_coe];exact ha
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le h
  have : Nonempty S := ⟨f (Classical.arbitrary β)⟩
  refine mem_image.mpr ⟨(u ∘ f,fun j => (Function.invFun u j).val),mem_univ _,?_⟩
  funext j
  change (Function.invFun u (u (f j))).val = a j
  rw [Function.leftInverse_invFun u.injective]

lemma heavy (hb : Fintype.card β=2*n) {a : β → α} (h : a∉diagonals β n α) :
    ∃ j, ∀ k, a k=a j → k=j := by
  by_contra! hn
  have hu : ∀ x∈univ.image a, 2≤(univ.filter (fun j => a j=x)).card := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨k,he,hk⟩ := hn j
    have hsub : ({j,k}:Finset (β))⊆univ.filter (fun t => a t=a j) := by
      intro t ht;rcases mem_insert.mp ht with rfl|ht
      · simp
      rw [mem_singleton.mp ht];simp [he]
    simpa [Ne.symm hk] using card_le_card hsub
  have hh := sum_le_sum hu
  rw [sum_card_fiberwise_eq_card_filter,sum_const,nsmul_eq_mul] at hh
  have ht := card_filter_le (univ : Finset (β)) (fun j => a j∈univ.image a)
  rw [card_univ,hb] at ht
  have hll := hh.trans ht
  rw [Nat.cast_id] at hll
  exact h (small_range a (by omega))

end FourSquareRefinement.High
