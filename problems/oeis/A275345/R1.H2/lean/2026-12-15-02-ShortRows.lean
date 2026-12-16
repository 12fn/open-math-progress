import HeadInt
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def shortRows (d m : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | l::ls, n::ns => bracketShort (d-l.sum) l m n && !(ns.contains n) && shortRows d m ls ns
  | _, _ => false

variable {d m n : ℕ} {l k : List ℕ} {ls : List (List ℕ)} {ns : List ℕ} {u : ℝ}

lemma short_find (h : shortRows d m ls ns = true) (hl : l ∈ ls) :
    ∃ n ∈ ns, bracketShort (d-l.sum) l m n = true := by
  induction ls generalizing ns with
  | nil => contradiction
  | cons head tail ih =>
    cases ns with
    | nil => simp [shortRows] at h
    | cons n ns =>
      simp only [shortRows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hl with rfl | he
      · exact ⟨n,List.mem_cons_self,h.1.1⟩
      obtain ⟨i,hi,hg⟩ := ih h.2 he
      exact ⟨i,List.mem_cons_of_mem _ hi,hg⟩

lemma MatchAt.same_short (h : MatchAt ((d-l.sum) ::ₘ l) ((d-k.sum) ::ₘ k) u) {j : ℕ} (hm : 0 < m)
    (hi : bracketShort (d-l.sum) l m n = true) (hj : bracketShort (d-k.sum) k m j = true) : n=j := by
  obtain ⟨a,b⟩ := h.short_bound hm hi
  obtain ⟨c,d⟩ := h.flip.short_bound hm hj
  have hn : n < j+1 := by exact_mod_cast a.trans d
  have hj : j < n+1 := by exact_mod_cast c.trans b
  omega

lemma MatchAt.no_short (h : MatchAt ((d-l.sum) ::ₘ l) ((d-k.sum) ::ₘ k) u) (hm : 0 < m)
    (hc : shortRows d m ls ns = true) (hl : l ∈ ls) (hk : k ∈ ls) : False := by
  induction ls generalizing ns with
  | nil => contradiction
  | cons head tail ih =>
    cases ns with
    | nil => simp [shortRows] at hc
    | cons n ns =>
      simp only [shortRows,Bool.and_eq_true,Bool.not_eq_true'] at hc
      have hn : n ∉ ns := by simpa using hc.1.2
      rcases List.mem_cons.mp hl with he | he <;>
        rcases List.mem_cons.mp hk with hf | hf
      · exact h.ne (by rw [he,hf])
      · obtain ⟨i,hi,hg⟩ := short_find hc.2 hf
        exact hn ((h.same_short hm (he.symm ▸ hc.1.1) hg).symm ▸ hi)
      · obtain ⟨i,hi,hg⟩ := short_find hc.2 he
        exact hn ((h.same_short hm hg (hf.symm ▸ hc.1.1)) ▸ hi)
      · exact ih hc.2 he hf

end
end Granvik
