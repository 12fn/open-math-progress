import Lower
namespace Six
open Tree

-- Arbitrary local ordering and arbitrary leaf names
inductive Same : Tree → Tree → Prop
| leaf {i j} : Same (l i) (l j)
| straight {x y a b} : Same x a → Same y b → Same (f x y) (f a b)
| swapped {x y a b} : Same x b → Same y a → Same (f x y) (f a b)

theorem Same.number {x y} (g : Same x y) (k : Nat) : Same x (numbered y k) := by
  induction g generalizing k with
  | leaf => exact .leaf
  | straight _ _ a b => exact .straight (a _) (b _)
  | swapped _ _ a b => exact .swapped (a _) (b _)

theorem Same.count {x y} (g : Same x y) : size x = size y := by
  induction g <;> simp [size] <;> omega

theorem pos (x : Tree) : 0 < size x := by
  induction x <;> simp [size] <;> omega

theorem push_mem (x y : Tree) (l : List Tree) : x ∈ push y l ↔ x = y ∨ x ∈ l := by
  induction l with
  | nil => simp [push]
  | cons z zs ih =>
    rw [push]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem sort_mem (x : Tree) (l : List Tree) : x ∈ l.foldr push [] ↔ x ∈ l := by
  induction l <;> simp_all [push_mem]

theorem total (a b : Tree) : ordered a b = true ∨ ordered b a = true := by
  simp [ordered]; omega

theorem trans {a b c : Tree} (h : ordered a b = true) (g : ordered b c = true) :
    ordered a c = true := by
  simp [ordered] at *; omega

theorem sizes {a b : Tree} (h : ordered a b = true) : size a ≤ size b := by
  simp [ordered] at h; omega

theorem join_mem {a b : Tree} {d}
    (ha : a ∈ roots d (size a)) (hb : b ∈ roots d (size b)) (h : ordered a b = true) :
    f a b ∈ roots (d+1) (size a + size b) := by
  have x := pos a
  have y := pos b
  have m := sizes h
  generalize ea : size a = i at *
  generalize eb : size b = j at *
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [show i.succ + j.succ = (i+j)+2 by omega, roots, sort_mem]
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩
  have e : i+j+1-i = j+1 := by omega
  simp only [e,if_pos m]
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,h⟩,rfl⟩⟩

theorem rooted_cover (x : Tree) (d : Nat) (le : size x ≤ d) :
    ∃ a ∈ roots d (size x), Same x a := by
  induction x generalizing d with
  | l i =>
    cases d with
    | zero => simp [size] at le
    | succ d => exact ⟨l 0,by simp [size,roots],.leaf⟩
  | f x y hx hy =>
    have px := pos x
    have py := pos y
    rw [size] at *
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨a,ha,sa⟩ := hx d (by omega)
      obtain ⟨b,hb,sb⟩ := hy d (by omega)
      rw [sa.count] at ha
      rw [sb.count] at hb
      rcases total a b with h|h
      · exact ⟨f a b, by rw [sa.count,sb.count]; exact join_mem ha hb h,.straight sa sb⟩
      · exact ⟨f b a, by rw [sa.count,sb.count,Nat.add_comm (size a)]; exact join_mem hb ha h,.swapped sa sb⟩

def Opposed (t : Tree) :=
  valid t = true ∧ ∃ u, valid u = true ∧ ∀ x, pc 18 x = 6 → Broken x t u

theorem byEdge (x y : Tree) (hx : size x = 9) (hy : size y = 9) :
    ∃ t, Same (f x y) t ∧ Opposed t := by
  obtain ⟨a,ha,sa⟩ := rooted_cover x 9 (by omega)
  obtain ⟨b,hb,sb⟩ := rooted_cover y 9 (by omega)
  rw [hx] at ha
  rw [hy] at hb
  rcases total a b with h|h
  · exact ⟨numbered (f a b) 0, (Same.straight sa sb).number 0, order18 _
      (List.mem_map.mpr ⟨_,List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨a,ha,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hb,h⟩,rfl⟩⟩),rfl⟩)⟩
  · exact ⟨numbered (f b a) 0, (Same.swapped sa sb).number 0, order18 _
      (List.mem_map.mpr ⟨_,List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨b,hb,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨ha,h⟩,rfl⟩⟩),rfl⟩)⟩

theorem three {a b c : Tree} (ha : a ∈ roots 9 (size a))
    (hb : b ∈ roots 9 (size b)) (hc : c ∈ roots 9 (size c))
    (n : size a + size b + size c = 18) (m : size c ≤ 8)
    (ab : ordered a b = true) (bc : ordered b c = true) :
    Opposed (numbered (f a (f b c)) 0) := by
  have i := sizes ab
  have j := sizes bc
  apply order18
  refine List.mem_map.mpr ⟨_,List.mem_append_right _ ?_,rfl⟩
  refine List.mem_flatMap.mpr ⟨size a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨size b,List.mem_range.mpr (by omega),?_⟩
  have e : 18-size a-size b = size c := by omega
  simp only [e,decide_eq_true i,decide_eq_true j,decide_eq_true m,Bool.and_self,if_true]
  refine List.mem_flatMap.mpr ⟨_,ha,List.mem_flatMap.mpr ⟨_,hb,?_⟩⟩
  simp only [ab,if_true]
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hc,bc⟩,rfl⟩

def Represents (x y z a b c : Tree) :=
  (Same x a ∧ Same y b ∧ Same z c) ∨ (Same x a ∧ Same y c ∧ Same z b) ∨
  (Same x b ∧ Same y a ∧ Same z c) ∨ (Same x c ∧ Same y a ∧ Same z b) ∨
  (Same x b ∧ Same y c ∧ Same z a) ∨ (Same x c ∧ Same y b ∧ Same z a)

theorem byVertex (x y z : Tree) (hx : size x ≤ 8) (hy : size y ≤ 8)
    (hz : size z ≤ 8) (sum : size x + size y + size z = 18) :
    ∃ p q r, Represents x y z p q r ∧ Opposed (f p (f q r)) := by
  obtain ⟨a,ha,sa⟩ := rooted_cover x 9 (by omega)
  obtain ⟨b,hb,sb⟩ := rooted_cover y 9 (by omega)
  obtain ⟨c,hc,sc⟩ := rooted_cover z 9 (by omega)
  rw [sa.count] at ha hx sum
  rw [sb.count] at hb hy sum
  rw [sc.count] at hc hz sum
  have ra := sa.number
  have rb := sb.number
  have rc := sc.number
  have aux : (ordered a b ∧ ordered b c) ∨ (ordered a c ∧ ordered c b) ∨
      (ordered b a ∧ ordered a c) ∨ (ordered b c ∧ ordered c a) ∨
      (ordered c a ∧ ordered a b) ∨ (ordered c b ∧ ordered b a) := by
    have l := total a b
    have m := total b c
    have n := total a c
    grind [trans]
  rcases aux with ⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  · refine ⟨_,_,_,?_,three ha hb hc sum hz l m⟩
    exact .inl ⟨ra _,rb _,rc _⟩
  · refine ⟨_,_,_,?_,three ha hc hb (by omega) hy l m⟩
    exact .inr (.inl ⟨ra _,rb _,rc _⟩)
  · refine ⟨_,_,_,?_,three hb ha hc (by omega) hz l m⟩
    exact .inr (.inr (.inl ⟨ra _,rb _,rc _⟩))
  · refine ⟨_,_,_,?_,three hb hc ha (by omega) hx l m⟩
    exact .inr (.inr (.inr (.inl ⟨ra _,rb _,rc _⟩)))
  · refine ⟨_,_,_,?_,three hc ha hb (by omega) hy l m⟩
    exact .inr (.inr (.inr (.inr (.inl ⟨ra _,rb _,rc _⟩))))
  · refine ⟨_,_,_,?_,three hc hb ha (by omega) hx l m⟩
    exact .inr (.inr (.inr (.inr (.inr ⟨ra _,rb _,rc _⟩))))

#print axioms byEdge
#print axioms byVertex
end Six
