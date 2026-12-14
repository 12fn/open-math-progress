import D119
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order)
open scoped Classical
variable {n : ℕ}

def Fork (n : ℕ) :=
  (∃ x ∈ ({4,6,53} : Finset ℕ), Free n x) ∨
    ∃ v ∈ ordered n, ∃ x ∈ ({4,6} : Finset ℕ), Free n (v-x)

theorem fork (hn : 8389969 < n) (hp : Previous n) (ha : a n ≤ 1) : Fork n := by
  rcases lt_or_ge 1 (ordered n).card with h|h
  · obtain ⟨a,ha',b,hb',hne⟩ := one_lt_card.mp h
    have hh : ∃ u v, u ∈ ordered n ∧ v ∈ ordered n ∧ u < v := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨a,b,ha',hb',h⟩
      · exact ⟨b,a,hb',ha',h⟩
    obtain ⟨u,v,hu,hv,hl⟩ := hh
    have he := (collapse ha hu hv).resolve_left hl.ne
    have ho := Runs.pair_set ha he (mem_ordered.mp hu).1 (mem_ordered.mp hv).1
    rcases lt_or_ge u 53 with h|h
    · left
      refine ⟨53,by simp,?_⟩
      by_contra hf
      have hm : 53 ∉ ordered n := by rw [ho,mem_insert,mem_singleton];omega
      have ht := forced (x:=53) hp (by decide +kernel) (by omega) hm hf ho
      have := pos_of_good (mem_ordered.mp ht).2
      omega
    obtain ⟨x,hx,hx'⟩ := tiny hp ho he hl h
    rcases hx' with h|h
    · exact Or.inl ⟨x,by simp at hx ⊢;tauto,h⟩
    · exact Or.inr ⟨v,hv,x,hx,h⟩
  · have ht : ∃ x ∈ ({4,6} : Finset ℕ), x ∉ ordered n := by
      by_contra! he
      have hh := card_le_one.mp h 4 (he 4 (by simp)) 6 (he 6 (by simp))
      omega
    obtain ⟨x,hx,h₁⟩ := ht
    refine Or.inl ⟨x,by simp at hx ⊢;tauto,?_⟩
    by_contra hf
    simp only [mem_insert,mem_singleton] at hx
    have h₂ : (intervalCount x).Prime := by rcases hx with rfl|rfl <;> decide
    obtain ⟨y,_,hy,_⟩ := avoid_one hp h₂ (by omega) h₁ hf 0
    obtain ⟨z,_,hz,hne⟩ := avoid_one hp h₂ (by omega) h₁ hf y
    exact hne (card_le_one.mp h z hz y hy)

theorem criterion
    (h : ∀ n > 8389969, Previous n → Tests n → Fork n → 1 < a n) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n 8389969 with hl|hl
    · exact Batch.through_pow23 hn hl
    have hp : Previous n := fun m hm hu => ih m hu hm
    by_contra! ha
    exact ha.not_gt (h n hl hp (constraints hl hp ha) (fork hl hp ha))

end A239428.Point
