import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace DCW
structure W where
  a : ℕ
  b : ℕ
  i : ℕ
  j : ℕ

structure E where
  tag : ℕ
  x : ℕ
  y : ℕ

def W.valid (v s : ℕ) (u : W) : Prop :=
  u.a < v ∧ u.b < v ∧ u.i < s ∧ u.j < s ∧ u.a ≠ u.b ∧ u.i ≠ u.j

-- Both orientations within a part. Cross pairs always start in V.
def edges (u : W) : List E :=
  [⟨0,u.a,u.b⟩,⟨0,u.b,u.a⟩,⟨1,u.i,u.j⟩,⟨1,u.j,u.i⟩,
   ⟨2,u.a,u.i⟩,⟨2,u.a,u.j⟩,⟨2,u.b,u.i⟩,⟨2,u.b,u.j⟩]

def Code (v s : ℕ) (l : List W) :=
  (∀ u ∈ l, W.valid v s u) ∧ (l.flatMap edges).Nodup

def Optimal (v s : ℕ) :=
  (∃ l, Code v s l ∧ l.length = s*(v-1)/4) ∧
  (∀ l, Code v s l → l.length ≤ s*(v-1)/4)

def star (i : ℕ) (l : List W) :=
  (l.flatMap edges).filter (fun e => e.tag == 2 && e.y == i)

theorem star_cons (i : ℕ) (u : W) (l : List W) :
    (star i (u::l)).length =
      (if i = u.i then 2 else 0) + (if i = u.j then 2 else 0) + (star i l).length := by
  simp only [star,List.flatMap_cons,List.filter_append,List.length_append]
  by_cases hi : u.i = i <;> by_cases hj : u.j = i <;>
    simp [edges, hi,hj, eq_comm (a := i)]

theorem star_even (i : ℕ) (l : List W) : (star i l).length % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [star_cons]; split_ifs <;> omega

theorem star_sum {v s : ℕ} {l : List W} (h : ∀ u ∈ l, W.valid v s u) :
    ∑ i ∈ Finset.range s, (star i l).length = 4*l.length := by
  induction l with
  | nil => simp [star]
  | cons u l ih =>
    obtain ⟨_,_,hi,hj,_⟩ := h u (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [star_cons, Finset.sum_add_distrib, ht]
    simp [hi,hj]
    omega

theorem star_bound {v s : ℕ} {l : List W} (h : Code v s l) (i : ℕ) :
    (star i l).length ≤ v := by
  have d : (star i l).Nodup := h.2.filter _
  have sub : star i l ⊆ (List.range v).map (fun a => E.mk 2 a i) := by
    intro e he
    obtain ⟨hm,ht,hy⟩ : e ∈ l.flatMap edges ∧ e.tag = 2 ∧ e.y = i := by
      simpa [star] using he
    obtain ⟨u,hu,he'⟩ := List.mem_flatMap.mp hm
    obtain ⟨ha,hb,_⟩ := h.1 u hu
    apply List.mem_map.mpr
    refine ⟨e.x,List.mem_range.mpr ?_,by rw [← ht,← hy]⟩
    simp [edges] at he'
    rcases he' with h'|h'|h'|h'|h'|h'|h'|h' <;> subst e <;> simp_all
  simpa using d.length_le_of_subset sub

theorem upper {v s : ℕ} (odd : v%2=1) (l : List W) (h : Code v s l) :
    l.length ≤ s*(v-1)/4 := by
  have hle : ∑ i ∈ Finset.range s, (star i l).length ≤ ∑ _i ∈ Finset.range s, (v-1) := by
    apply Finset.sum_le_sum
    intro i _
    have := star_bound h i
    have := star_even i l
    omega
  rw [star_sum h.1] at hle
  simp at hle
  omega
end DCW
