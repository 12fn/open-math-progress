import SJ
namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

open scoped Classical

def pick {t : Finset (Fin 4)} (he : 2*k+D+2=2*l) (ht : t ∈ choices) :
    Col l ↪ Row k (D+4) :=
  let h : Fintype.card (Col l) = Fintype.card (rows k D t) := by
    rw [← Nat.card_eq_fintype_card (α := ↥(rows k D t)),Nat.card_coe_set_eq]
    rw [rows_card,(Finset.mem_powersetCard.mp ht).2,he]
    simp [Col,two_mul]
  (Fintype.equivOfCardEq h).toEmbedding.trans (Function.Embedding.subtype _)

theorem pick_range {t : Finset (Fin 4)} (he : 2*k+D+2=2*l) (ht : t ∈ choices) :
    Set.range (pick he ht) = rows k D t := by
  unfold pick
  generalize_proofs hc
  let e := Fintype.equivOfCardEq hc
  change Set.range ((Subtype.val : rows k D t → _) ∘ e) = _
  rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,Subtype.range_coe]

variable {r : ℕ}

theorem one_of_six (e : Exception n) (eq : s+r=n)
    (hls : l ≤ s) (hk : 0 < k) (hd : 0 < D) (he : 2*k+D+2=2*l) :
    ∃ t, ∃ ht : t ∈ choices, cost s r l k D ≤ Shifted.bound s n (pick he ht) := by
  obtain ⟨f,hs,hf⟩ := necessary e eq hls hk hd he
  obtain ⟨t,ht,h⟩ := classify hs he
  exact ⟨t,ht,hf.trans_eq (bound_eq hs he (h.trans (pick_range he ht).symm) s n)⟩

def Sufficient (n s r l k D : ℕ) : Prop :=
  s+r=n ∧ l ≤ s ∧ 0 < k ∧ 0 < D ∧ ∃ he : 2*k+D+2=2*l,
    ∀ t, ∀ ht : t ∈ choices, Shifted.bound s n (pick he ht) < cost s r l k D

open OMA.S_oeis_a274721

theorem from_six (cover : ∀ n : ℕ, 105000000 < n → ∃ s r l k D, Sufficient n s r l k D) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨s,r,l,k,D,eq,hls,hk,hd,he,h⟩ := cover n (exception_large e)
  obtain ⟨t,ht,hf⟩ := one_of_six e eq hls hk hd he
  exact (h t ht).not_ge hf

end
end OMA.A274721.Interpolation.Prefix
