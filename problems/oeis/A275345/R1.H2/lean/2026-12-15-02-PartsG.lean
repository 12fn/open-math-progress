import CodeG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def partLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, d, _ => if d = 0 then [[]] else []
  | f+1, d, n => if d = 0 then [[]] else
    (List.range (min d n)).flatMap fun i =>
      (partLists f (d-(i+1)) (i+1)).map fun l => (i+1)::l

lemma partLists_cover {s : Multiset ℕ} {f n : ℕ} (hf : s.sum ≤ f)
    (hn : ∀ i ∈ s, i ≤ n) (hs : ∀ i ∈ s, 1 ≤ i) :
    ∃ l ∈ partLists f s.sum n, (l : Multiset ℕ) = s := by
  induction f generalizing s n with
  | zero =>
    have hz : s = 0 := by
      by_contra hh
      obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hh
      have := hs _ hi
      have := Multiset.le_sum_of_mem hi
      omega
    simp [hz,partLists]
  | succ f ih =>
    by_cases hh : s = 0
    · simp [hh,partLists]
    obtain ⟨b,hb,hle⟩ := s.toFinset.exists_max_image id (by simpa using hh)
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp hb)
    have h1 := hs b (Multiset.mem_cons_self _ _)
    have h2 := hn b (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons] at hf
    obtain ⟨l,hl,he⟩ := ih (s := t) (n := b) (by omega)
      (fun i hi => hle i (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem hi)))
      (fun i hi => hs _ (Multiset.mem_cons_of_mem hi))
    refine ⟨b::l,?_,by rw [← he]; rfl⟩
    rw [Multiset.sum_cons,partLists,if_neg (by omega),List.mem_flatMap]
    refine ⟨b-1,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel h1,Nat.add_sub_cancel_left,List.mem_map]
    exact ⟨l,hl,rfl⟩

end
end Granvik
