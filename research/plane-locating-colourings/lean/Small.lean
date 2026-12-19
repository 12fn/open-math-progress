import Mathlib.Data.List.Sort
import Large
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace Plane
variable {F : Type} [Field F]
def hood (E : List F) : S F → List (S F)
  | .inl (x,y) => .inr (some x) :: E.map (fun m => .inl (m,x*m-y))
  | .inr (some a) => .inr none :: E.map (fun b => .inl (a,b))
  | .inr none => .inr none :: E.map (fun a => .inr (some a))

lemma hood_mem (E : List F) (all : ∀ x, x ∈ E) (v w : S F) :
    w ∈ hood E v ↔ inc v w := by
  rcases v with ⟨x,y⟩|(_|x) <;> rcases w with ⟨m,b⟩|(_|m) <;>
    simp [inc,hood,all,eq_sub_iff_add_eq,eq_comm,add_comm]

def nearby (E : List F) : S F ⊕ S F → List (S F ⊕ S F)
  | .inl v => (hood E v).map .inr
  | .inr v => (hood E v).map .inl

lemma near_mem (E : List F) (all : ∀ x, x ∈ E) (v w : S F ⊕ S F) :
    w ∈ nearby E v ↔ adj v w := by
  rcases v with v|v <;> rcases w with w|w <;>
    simp [adj, nearby, hood_mem E all,mirror v]

def domain (E : List F) : List (S F) :=
  .inr none :: (E.map (fun x => .inr (some x))) ++
    E.flatMap fun x => E.map fun y => .inl (x,y)

def vertices (E : List F) := (domain E).map Sum.inl ++ (domain E).map Sum.inr

lemma vertices_mem (E : List F) (all : ∀ x, x ∈ E) (v : S F ⊕ S F) :
    v ∈ vertices E := by
  have aux (a : S F) : a ∈ domain E := by
    rcases a with ⟨x,y⟩|(_|x) <;> simp [domain, all]
  cases v <;> simp [vertices, aux]

variable {k : ℕ}
def good (E : List F) (c : S F ⊕ S F → Fin k) (v : S F ⊕ S F) :=
  !(((nearby E v).map c).contains (c v))

def sig (E : List F) (c : S F ⊕ S F → Fin k) (v : S F ⊕ S F) :=
  let ns := (nearby E v).map c
  (c v, (List.finRange k).map (fun z => ns.contains z))

def pack (s : Fin k × List Bool) : ℕ :=
  s.2.foldl (fun a b => 2*a + b.toNat) s.1.val

def sorted (l : List ℕ) := l.insertionSort (· ≤ ·)

lemma certKeys (l : List (Fin k × List Bool))
    (hs : (sorted (l.map pack)).IsChain (· < ·)) : l.Nodup := by
  have hn : (l.map pack).Nodup :=
    (List.perm_insertionSort _ _).nodup (hs.pairwise.imp (fun h => ne_of_lt h))
  exact List.Nodup.of_map _ hn

lemma certified (E : List F) (all : ∀ x, x ∈ E) (c : S F ⊕ S F → Fin k)
    (prop : (vertices E).all (good E c) = true)
    (hs : (sorted (((vertices E).map (sig E c)).map pack)).IsChain (· < ·)) :
    HasNL (@adj F _) k := by
  have inj := certKeys _ hs
  refine ⟨c,?_,?_⟩
  · intro v w h e
    have t := List.all_eq_true.mp prop v (vertices_mem E all v)
    have mem : c v ∈ (nearby E v).map c :=
      List.mem_map.mpr ⟨w, (near_mem E all v w).mpr h, e.symm⟩
    simp [good,mem] at t
  intro v w e h
  have hs : sig E c v = sig E c w := by
    have m (v : S F ⊕ S F) (z : Fin k) :
        ((nearby E v).map c).contains z = true ↔ seesC adj c v z := by
      simp [seesC, near_mem E all]
    apply Prod.ext e
    apply List.map_congr_left
    intro z _
    exact Bool.eq_iff_iff.mpr (by rw [m,m,h])
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp (vertices_mem E all v)
  obtain ⟨b,hb⟩ := List.mem_iff_get.mp (vertices_mem E all w)
  have hab : a = b := by
    have hi := List.nodup_iff_injective_get.mp inj
    let cast (j : Fin (vertices E).length) :
        Fin ((vertices E).map (sig E c)).length := ⟨j.val,by simp⟩
    have eq : cast a = cast b := by
      apply hi
      simpa [cast,List.get_eq_getElem] using (show sig E c ((vertices E).get a) =
        sig E c ((vertices E).get b) by rw [ha,hb,hs])
    have ecast := congrArg Fin.val eq
    exact Fin.ext ecast
  rw [← ha, ← hb, hab]
end Plane
