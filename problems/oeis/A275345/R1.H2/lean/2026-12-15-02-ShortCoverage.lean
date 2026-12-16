import ShortRows
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def smallTails (d : ℕ) : List (List ℕ) :=
  partLists 3 3 3 ++ partLists 4 4 4 ++
    (List.range (min (if d < 47 then 9 else 3) (d/2-4))).map (fun i => [5+i])

def tailChecks : ℕ → ℕ → List (List ℕ) → Bool
  | _, _, [] => true
  | m, d, l::ls => shortRows d m (smallTails d) l && tailChecks m (d+1) ls

def ShortGood (d : ℕ) := ∃ m ns, 0 < m ∧ shortRows d m (smallTails d) ns = true

lemma tailChecks_good {m d k : ℕ} {ls : List (List ℕ)} (hm : 0 < m)
    (h : tailChecks m d ls = true) (hd : d ≤ k) (hk : k < d+ls.length) : ShortGood k := by
  induction ls generalizing d with
  | nil => simp at hk;omega
  | cons l ls ih =>
    rw [tailChecks,Bool.and_eq_true] at h
    rw [List.length_cons] at hk
    rcases hd.eq_or_lt with rfl|hd
    · exact ⟨m,l,hm,h.1⟩
    · exact ih h.2 hd (by omega)

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma short_cover {d : ℕ} (hs : ∀ i ∈ s, 1 ≤ i)
    (hl : s.sum=3 ∨ s.sum=4) :
    ∃ l ∈ smallTails d, (l : Multiset ℕ)=s := by
  obtain ⟨l,he,hh⟩ := partLists_cover (le_refl s.sum)
    (fun i hi => Multiset.le_sum_of_mem hi) hs
  refine ⟨l,List.mem_append.mpr (.inl (List.mem_append.mpr ?_)),hh⟩
  rcases hl with hl|hl <;> rw [hl] at he
  · exact Or.inl he
  · exact Or.inr he

lemma MatchAt.cover_long (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hs : s.sum=3)
    (hb : ∀ i ∈ t, i ≤ b) :
    ∃ l ∈ smallTails (a+3), (l : Multiset ℕ)=t := by
  obtain ⟨hl,hu⟩ := h.three_range hs hb
  rcases hl.eq_or_lt with hh | hh
  · exact short_cover (fun i hi => h.ht _ (Multiset.mem_cons_of_mem hi)) (.inr hh.symm)
  have he := h.single_long_tail hs hh hu
  have hle : t.sum ≤ b := hb _ ((congrArg (fun v : Multiset ℕ => t.sum ∈ v) he).mpr (Multiset.mem_singleton_self _))
  have hd := h.hd
  rw [Multiset.sum_cons,Multiset.sum_cons,hs] at hd
  refine ⟨[t.sum],List.mem_append.mpr (.inr (List.mem_map.mpr
    ⟨t.sum-5,List.mem_range.mpr ?_,by rw [Nat.add_sub_of_le hh]⟩)),he.symm⟩
  split_ifs with hg
  · omega
  · have := h.three_limit hs hu (by omega)
    omega

lemma MatchAt.check_three (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hs : s.sum=3)
    (hb : ∀ i ∈ t, i ≤ b) (hc : ShortGood (a+3)) : False := by
  obtain ⟨m,ns,hm,hc⟩ := hc
  obtain ⟨l,hl,he⟩ := short_cover (d := a+3) (s := s)
    (fun i hi => h.hs _ (Multiset.mem_cons_of_mem hi)) (.inl hs)
  obtain ⟨k,hk,hf⟩ := h.cover_long hs hb
  have hd := h.hd
  rw [Multiset.sum_cons,Multiset.sum_cons,hs] at hd
  have hl' : l.sum=s.sum := by rw [← he];rfl
  have hk' : k.sum=t.sum := by rw [← hf];rfl
  have hh : MatchAt ((a+3-l.sum) ::ₘ l) ((a+3-k.sum) ::ₘ k) u := by
    rw [show a+3-l.sum=a by omega,show a+3-k.sum=b by omega,he,hf]
    exact h
  exact hh.no_short hm hc hl hk

end
end Granvik
