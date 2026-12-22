import Model
namespace Companion
open Classical Function Finset
noncomputable section
variable {n : ℕ} {B : Type}
def diff (c v : Cache n B) := univ.filter (fun s => c s ≠ v s)
def Paid (xs : List (Page n B)) (v : Cache n B) (k : ℕ) :=
  ∃ c d, Run xs c d ∧ d + (diff c v).card ≤ k

variable {xs : List (Page n B)} {v w : Cache n B} {p : Page n B} {k : ℕ}

theorem initial (v : Cache n B) : Paid [] v (2*n+1) := by
  refine ⟨_,_,.start,?_⟩
  rw [zero_add, ← slots]; exact card_le_univ _

theorem lazy_service (a : Paid xs v k) (l : legal v) (h : has v p) :
    Paid (p::xs) v k := by
  obtain ⟨c,d,r,b⟩ := a
  by_cases f : has c p
  · exact ⟨c,d,.hit r f,b⟩
  obtain ⟨s,u⟩ := h
  refine ⟨_,_,.miss r f (l s p u),?_⟩
  have lt : diff (put c s p) v ⊂ diff c v := by
    constructor
    · intro t ht
      simp only [diff, mem_filter, mem_univ, true_and] at *
      by_cases e : t = s
      · subst t; simp [u] at ht
      · rwa [away _ _ e] at ht
    · intro sub
      have hs : s ∈ diff c v := by
        simp only [diff, mem_filter, mem_univ, true_and, u]
        exact fun e => f ⟨s,e⟩
      have := sub hs
      simp [diff,u] at this
  have := card_lt_card lt
  omega

theorem change_one (a : Paid xs v k) (s : Slot n)
    (e : ∀ t, t ≠ s → w t = v t) : Paid xs w (k+1) := by
  obtain ⟨c,d,r,b⟩ := a
  refine ⟨c,d,r,?_⟩
  have sub : diff c w ⊆ insert s (diff c v) := by
    intro t ht
    by_cases eq : t = s
    · exact mem_insert.mpr (.inl eq)
    · apply mem_insert_of_mem
      simpa [diff,e t eq] using ht
  have := (card_le_card sub).trans (card_insert_le ..)
  omega
end
end Companion
