import PartsG
import IntScore
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def validRows (m : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | l::ls, n::ns => bracket l m n && !(ns.contains n) && validRows m ls ns
  | _, _ => false

def certifies (d m : ℕ) (ns : List ℕ) := validRows m (partLists d d d) ns

variable {m n : ℕ} {l k : List ℕ} {ls : List (List ℕ)} {ns : List ℕ} {u : ℝ}

lemma find_row (h : validRows m ls ns = true) (hl : l ∈ ls) :
    ∃ n ∈ ns, bracket l m n = true := by
  induction ls generalizing ns with
  | nil => contradiction
  | cons head tail ih =>
    cases ns with
    | nil => simp [validRows] at h
    | cons n ns =>
      simp only [validRows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hl with rfl | he
      · exact ⟨n,List.mem_cons_self,h.1.1⟩
      obtain ⟨i,hi,hg⟩ := ih h.2 he
      exact ⟨i,List.mem_cons_of_mem _ hi,hg⟩

lemma MatchAt.same_row (h : MatchAt l k u) {j : ℕ} (hm : 0 < m)
    (hi : bracket l m n = true) (hj : bracket k m j = true) : n=j := by
  obtain ⟨a,b⟩ := h.bracket_bound hm hi
  obtain ⟨c,d⟩ := h.flip.bracket_bound hm hj
  have hn : n < j+1 := by exact_mod_cast a.trans d
  have hj : j < n+1 := by exact_mod_cast c.trans b
  omega

lemma MatchAt.no_row (h : MatchAt l k u) (hm : 0 < m)
    (hc : validRows m ls ns = true) (hl : l ∈ ls) (hk : k ∈ ls) : False := by
  induction ls generalizing ns with
  | nil => contradiction
  | cons head tail ih =>
    cases ns with
    | nil => simp [validRows] at hc
    | cons n ns =>
      simp only [validRows,Bool.and_eq_true,Bool.not_eq_true'] at hc
      have hn : n ∉ ns := by simpa using hc.1.2
      rcases List.mem_cons.mp hl with he | he <;>
        rcases List.mem_cons.mp hk with hf | hf
      · exact h.ne (by rw [he,hf])
      · obtain ⟨i,hi,hg⟩ := find_row hc.2 hf
        exact hn ((h.same_row hm (he.symm ▸ hc.1.1) hg).symm ▸ hi)
      · obtain ⟨i,hi,hg⟩ := find_row hc.2 he
        exact hn ((h.same_row hm hg (hf.symm ▸ hc.1.1)) ▸ hi)
      · exact ih hc.2 he hf

lemma MatchAt.cert_exclude {s t : Multiset ℕ} (h : MatchAt s t u) (hm : 0 < m)
    (hc : certifies s.sum m ns = true) : False := by
  obtain ⟨l,hl,rfl⟩ := partLists_cover (le_refl s.sum)
    (fun i hi => Multiset.le_sum_of_mem hi) h.hs
  obtain ⟨k,hk,rfl⟩ := partLists_cover (le_refl t.sum)
    (fun i hi => Multiset.le_sum_of_mem hi) h.ht
  rw [← h.hd] at hk
  exact h.no_row hm hc hl hk

end
end Granvik
