import Majority

namespace Diversity

def rankOf (w : Nat) : Rank := fun x => (w >>> (4 * x)) % 16

def validB (X : Names) (D : Domain) : Bool :=
  D.all fun w => X.all fun a => X.all fun b => (a == b) || !(w a == w b)

def chainB (D : Domain) (a b c : Nat) : Bool :=
  D.any fun w => decide (w a < w b) && decide (w b < w c)

def freeB (X : Names) (D : Domain) : Bool :=
  X.all fun a => X.all fun b => X.all fun c =>
    !(chainB D a b c && chainB D b c a && chainB D c a b)

theorem valid_sound {X : Names} {D : Domain} (h : validB X D) : Valid X D := by
  simp only [validB,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  intro w hw a ha b hb ne
  exact (h w hw a ha b hb).resolve_left ne

theorem chain_iff {D : Domain} {a b c : Nat} : chainB D a b c ↔ Chain D a b c := by
  simp [chainB,Chain,List.any_eq_true]

theorem free_sound {X : Names} {D : Domain} (h : freeB X D) : Free X D := by
  simp only [freeB,List.all_eq_true] at h
  intro a ha b hb c hc p q r
  have g := h a ha b hb c hc
  rw [chain_iff.mpr p,chain_iff.mpr q,chain_iff.mpr r] at g
  contradiction

def hashView (matrix : List (List Bool)) : Nat :=
  matrix.foldl (fun n row => row.foldl (fun m b => 2*m + b.toNat) n) 0

def increasing : List Nat → Bool
  | a :: b :: l => decide (a < b) && increasing (b :: l)
  | _ => true

private theorem inc_chain (l : List Nat) (h : increasing l) : List.IsChain (· < ·) l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b bs =>
      simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
      exact List.isChain_cons_cons.mpr ⟨h.1,ih h.2⟩

def selectRows (D : Domain) (ids : List Nat) : Domain := ids.filterMap fun i => D[i]?

def test (s : Nat) (D : Domain) (S : Names) (ids : List Nat) : Bool :=
  let L := selectRows D ids
  decide (s ≤ L.length) && increasing ((L.map (view S)).map hashView)

theorem test_sound {s : Nat} {D : Domain} {S : Names} {ids : List Nat}
    (h : test s D S ids) : Rich S D s := by
  obtain ⟨len,inc⟩ := Bool.and_eq_true _ _ |>.mp h
  refine ⟨selectRows D ids,?_,of_decide_eq_true len,?_⟩
  · intro w hw
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hw
    exact List.mem_of_getElem? hi
  · exact List.Nodup.of_map hashView (List.isChain_iff_pairwise.mp (inc_chain _ inc)).nodup

def allSix (s : Nat) (D : Domain) : List Names → List (List Nat) → Bool
  | [], [] => true
  | S :: tail, ids :: rest => test s D S ids && allSix s D tail rest
  | _, _ => false

private theorem all_sound {s : Nat} {D : Domain} {sets : List Names} {rows : List (List Nat)}
    (h : allSix s D sets rows) : ∀ S ∈ sets, Rich S D s := by
  induction sets generalizing rows with
  | nil => simp
  | cons A tail ih =>
    cases rows with
    | nil => contradiction
    | cons ids rest =>
      simp only [allSix,Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr ⟨test_sound h.1,ih h.2⟩

theorem lower {n s : Nat} {D : Domain} {rows : List (List Nat)}
    (v : validB (List.range n) D) (f : freeB (List.range n) D)
    (checks : allSix s D ((List.range n).sublistsLen 6) rows) :
    Valid (List.range n) D ∧ CD (List.range n) D ∧ Abundant (List.range n) D s := by
  refine ⟨valid_sound v,transitive (valid_sound v) (free_sound f),?_⟩
  intro S sub nd len
  let A := (List.range n).filter (fun x => x ∈ S)
  have sa : S ⊆ A := fun x hx => List.mem_filter.mpr ⟨sub hx,decide_eq_true hx⟩
  have back : A ⊆ S := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have al : A.length = 6 := by
    have h1 := nd.length_le_of_subset sa
    have h2 : A.length ≤ S.length := (List.nodup_range.filter _).length_le_of_subset back
    omega
  exact rich_mono back (all_sound checks A (List.mem_sublistsLen.mpr ⟨List.filter_sublist,al⟩))

end Diversity
