import Bundle2
namespace A239428.Collision
open A239428.Translates
open Finset

def clean (B U : Finset ℕ) := ∀ x ∈ U, ∀ y ∈ U, x-y ∉ B

theorem clean_insert {B U : Finset ℕ} {x : ℕ} (hc : clean B U) (hB : 0 ∉ B)
    (hx : x ∉ exclude B U) : clean B (insert x U) := by
  intro a ha b hb
  rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with h|hb
  · simpa [h] using hB
  · exact (excluded hx hb hB).1
  · rw [h]
    exact (excluded hx ha hB).2
  · exact hc _ ha _ hb

def cost (s : ℕ) (B : Finset ℕ) := s*(1+2*B.card)

theorem common_clean {T E B : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card^2 ≤ 4*F*(R t).card ∧ 2*cost s B ≤ (R t).card)
    (hs : cost s B ≤ E.card) (he : 0 < E.card) (hB : 0 ∉ B) (j : ℕ) (hj : j ≤ s) :
    ∃ U ⊆ E, U.card = j ∧ clean B U ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      E.card^j*T.card ≤ (8*F)^j * V.card := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [clean],T,Subset.rfl,fun _ _ => empty_subset _,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,hc,hh',V,hv,ha,hb⟩ := ih (by omega)
    have ht : (exclude B U).card < cost s B :=
      (exclude_card B U).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    obtain ⟨x,hx,ht⟩ := select_one (T := V) (R := R) (fun t h => hh t (hv h)) ht hs he
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have hn : x ∉ U := fun h => hx' (mem_union_left _ h)
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hn,hc],clean_insert hh' hB hx',
      retain V R x,(filter_subset ..).trans hv,?_,?_⟩
    · intro t h
      obtain ⟨ht,h'⟩ := mem_filter.mp h
      exact insert_subset h' (ha t ht)
    · rw [pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_left E.card hb,Nat.mul_le_mul_left ((8*F)^j) ht]
end A239428.Collision
