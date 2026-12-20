import Protocol
import Data
namespace UPB
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

abbrev Row := Fin 11
def allRows := List.finRange 11
def sites : List ℕ := [1,2,3,4,5,6,7]
def table : List (List ℤ) := [
  [1,1,1,1,1,1,1],
  [1,2,2,2,-1,2,2],
  [-1,2,1,3,3,3,3],
  [-1,1,2,4,4,4,-3],
  [4,-1,5,-2,5,-3,5],
  [4,-1,1,-3,6,-2,-5],
  [-4,7,-2,7,-3,-1,7],
  [-4,-7,-2,-3,6,8,-1],
  [9,-7,-1,-4,-5,-8,-2],
  [9,7,-1,-7,-4,-2,-5],
  [-9,-2,-5,-1,-6,-4,-7]]

def letter (c : ℕ) (i : Row) := (table[i.val]?.getD [])[c-1]?.getD 0

def ray (a : Axes) (c : ℕ) (i : Row) : ℤ × ℤ :=
  let t := letter c i
  let u := ((a[c-1]?.getD []).lookup t.natAbs).getD (0,0)
  if t < 0 then (-u.2,u.1) else u

def dot (x y : ℤ × ℤ) := x.1*y.1 + x.2*y.2

def gram (a : Axes) (s : List ℕ) (i j : Row) : ℤ :=
  (s.map fun c => dot (ray a c i) (ray a c j)).prod

def side (s : List ℕ) := sites.filter (fun c => !(s.contains c))
def weight (w : List ℤ) (i : Row) := w[i.val]?.getD 0
def first (s : List ℕ) (w : List ℤ) (i j : Row) :=
  weight w i * weight w j * gram good s i j
def second (s : List ℕ) := gram good (side s)

def smaller (s : List ℕ) (w : List ℤ) (i : Row) : Bool :=
  let g := first s w
  decide ((List.ofFn fun j : Row => |if i = j then 0 else g i j|).sum < g i i)

def checkCut (s : List ℕ) (w : List ℤ) : Bool :=
  allRows.all fun i => decide (0 < weight w i) && smaller s w i &&
    allRows.all fun j => i == j || first s w i j == 0 || second s i j == 0

def four := sites.sublists.filter fun s => s.length == 4

theorem coverage : four.all (fun s => (cases4.map Prod.fst).contains s) = true := by
  decide +kernel

theorem certified : cases4.all (fun p => checkCut p.1 p.2) = true := by
  decide +kernel

lemma gram_symm (a : Axes) (s : List ℕ) (i j : Row) : gram a s i j = gram a s j i := by
  have h (x y : ℤ × ℤ) : dot x y = dot y x := by unfold dot; ring
  unfold gram
  simp_rw [show ∀ c, dot (ray a c i) (ray a c j) = dot (ray a c j) (ray a c i) from
    fun _ => h _ _]

theorem simultaneous (s : List ℕ) (hs : s ∈ four) :
    ∃ w, (∀ i, 0 < weight w i) ∧ OneWay
      (fun i j => (first s w i j : ℝ)) (fun i j => (second s i j : ℝ)) := by
  have hm := List.all_eq_true.mp coverage s hs
  obtain ⟨⟨t,w⟩,hw,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm)
  change t = s at he
  subst t
  have hc : checkCut s w = true := List.all_eq_true.mp certified _ hw
  simp only [checkCut, allRows, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hc
  refine ⟨w, fun i => (hc i).1.1, protocol _ _ ?_ ?_ ?_ ?_⟩
  · intro i j
    rw [first, first, gram_symm good s i j, mul_comm (weight w i)]
  · intro i j
    unfold second; rw [gram_symm good (side s) i j]
  · intro i
    have h := (hc i).1.2
    simp only [smaller, decide_eq_true_eq, List.sum_ofFn] at h
    rw [slack, sub_pos]
    have e := (Int.cast_lt (R := ℝ)).mpr h
    push_cast at e
    simpa only [off, apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero] using e
  · intro i j hij
    rcases (hc i).2 j with (h | h) | h
    · contradiction
    · exact .inl (by rw [h, Int.cast_zero])
    · exact .inr (by rw [h, Int.cast_zero])
end UPB
#print axioms UPB.simultaneous
