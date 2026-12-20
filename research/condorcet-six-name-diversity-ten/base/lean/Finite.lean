import Upper
import Mathlib.Data.List.Permutation

namespace Diversity

def canonical (S : Names) (w : Rank) := S.mergeSort (fun a b => decide (w a ≤ w b))
def pos (p : Names) : Rank := fun a => p.idxOf a

private theorem canon_perm (S : Names) (w : Rank) : (canonical S w).Perm S :=
  List.mergeSort_perm _ _

private theorem canon_cmp {S : Names} {w : Rank}
    (v : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → w a ≠ w b) (a : Nat) (ha : a ∈ S) (b : Nat) (hb : b ∈ S) :
    pos (canonical S w) a < pos (canonical S w) b ↔ w a < w b := by
  let p := canonical S w
  have sorted : p.Pairwise (fun i j => w i ≤ w j) := by
    have h := List.pairwise_mergeSort (le := fun i j => decide (w i ≤ w j))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
      (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => Nat.le_total _ _) S
    exact h.imp fun t => of_decide_eq_true t
  have mem : S ⊆ p := (canon_perm _ _).symm.subset
  have x := List.idxOf_lt_length_iff.mpr (mem ha)
  have y := List.idxOf_lt_length_iff.mpr (mem hb)
  have ax := List.getElem_idxOf x
  have by' := List.getElem_idxOf y
  change p.idxOf a < p.idxOf b ↔ _
  constructor
  · intro lt
    have le := List.pairwise_iff_getElem.mp sorted _ _ x y lt
    rw [ax,by'] at le
    exact lt_of_le_of_ne le (v _ ha _ hb (fun e => by rw [e] at lt; omega))
  · intro lt
    rcases Nat.lt_trichotomy (p.idxOf a) (p.idxOf b) with u|u|u
    · exact u
    · have e := List.getElem_idxOf (show p.idxOf a < p.length from x)
      have eq : p[p.idxOf a] = p[p.idxOf b] := by simp only [u]
      rw [e,by'] at eq
      rw [eq] at lt
      omega
    · have le := List.pairwise_iff_getElem.mp sorted _ _ y x u
      rw [ax,by'] at le
      omega

/-- Number of ordinary permutation words admitted by the rules on S. -/
noncomputable def score (S : Names) (f : System) : Nat := by
  classical
  exact (S.permutations.filter fun p => decide (Follows S [pos p] f)).length

def EmptyTable (n s : Nat) :=
  ∀ f : System, ∃ S ∈ (List.range n).sublistsLen 6, score S f < s

private theorem below_score {S : Names} {L : Domain} {f : System}
    (v : Valid S L) (follow : Follows S L f) (nd : (L.map (view S)).Nodup) :
    L.length ≤ score S f := by
  classical
  have unique : (L.map (canonical S)).Nodup := by
    simp only [List.Nodup,List.pairwise_map] at nd ⊢
    apply nd.imp_of_mem
    intro a b ha hb ne eq
    apply ne
    apply view_eq.mpr
    intro x hx y hy
    simp only [decide_eq_decide]
    rw [←canon_cmp (v a ha) x hx y hy,←canon_cmp (v b hb) x hx y hy,eq]
  have fit : ∀ w ∈ L, Follows S [pos (canonical S w)] f := by
    intro w hw a ha b hb c hc ab bc
    have transfer : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ¬Chain L i j k →
        ¬Chain [pos (canonical S w)] i j k := by
      rintro i hi j hj k hk no ⟨u,mem,lt,lt'⟩
      obtain rfl := List.mem_singleton.mp mem
      exact no ⟨w,hw,(canon_cmp (v w hw) i hi j hj).mp lt,(canon_cmp (v w hw) j hj k hk).mp lt'⟩
    have ok := follow _ ha _ hb _ hc ab bc
    cases e : f a b c <;> rw [e] at ok
    · exact ⟨transfer _ hb _ ha _ hc ok.1,transfer _ hc _ ha _ hb ok.2⟩
    · exact ⟨transfer _ hb _ hc _ ha ok.1,transfer _ hc _ hb _ ha ok.2⟩
    · exact ⟨transfer _ hb _ ha _ hc ok.1,transfer _ hb _ hc _ ha ok.2⟩
    · exact ⟨transfer _ ha _ hc _ hb ok.1,transfer _ hc _ ha _ hb ok.2⟩
    · exact ⟨transfer _ hc _ ha _ hb ok.1,transfer _ hc _ hb _ ha ok.2⟩
    · exact ⟨transfer _ ha _ hc _ hb ok.1,transfer _ hb _ hc _ ha ok.2⟩
  rw [← List.length_map (f := canonical S) (as := L)]
  unfold score
  apply unique.length_le_of_subset
  intro p hp
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
  exact List.mem_filter.mpr ⟨List.mem_permutations.mpr (canon_perm _ _),decide_eq_true (fit _ hw)⟩

theorem obstruction_of_empty {n s : Nat} (h : EmptyTable n s) : Obstruction n s := by
  intro f
  obtain ⟨S,mem,small⟩ := h f
  refine ⟨S,mem,?_⟩
  rintro ⟨L,v,follow,len,nd⟩
  exact Nat.not_le_of_gt small (len.trans (below_score v follow nd))

#print axioms obstruction_of_empty
end Diversity
