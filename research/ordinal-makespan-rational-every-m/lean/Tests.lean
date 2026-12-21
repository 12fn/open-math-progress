import Vertices
import Mathlib.Algebra.Algebra.Rat

open Finset
namespace OrdinalSched
namespace Poly
variable {m H : ℕ}

abbrev Vec (H : ℕ) := Fin H → ℝ
abbrev Place (m H : ℕ) := Fin H → Fin m
abbrev Row (H : ℕ) := Vec H →ₗ[ℝ] ℝ
abbrev Idx (m H : ℕ) := Fin m ⊕ Fin H ⊕ Fin H ⊕ {p : Fin H × Fin H // p.1 ≤ p.2}

def coord (j : Fin H) : Row H := LinearMap.proj j

def cost (b : Place m H) (i : Fin m) : Row H :=
  ∑ j, if b j = i then coord j else 0

def mass (H : ℕ) : Row H := ∑ j, coord j

theorem cost_eq (b : Place m H) (i : Fin m) (x : Vec H) :
    cost b i x = ∑ j, if b j = i then x j else 0 := by
  rw [cost,LinearMap.sum_apply]
  apply sum_congr rfl
  intro j _
  split <;> rfl

theorem mass_eq (x : Vec H) : mass H x = ∑ j, x j := by
  rw [mass,LinearMap.sum_apply]; rfl

def rows (b : Place m H) : Idx m H → Row H
  | .inl i => cost b i
  | .inr (.inl j) => -coord j
  | .inr (.inr (.inl j)) => coord j
  | .inr (.inr (.inr p)) => coord p.val.2 - coord p.val.1

def rhs : Idx m H → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 0

theorem bounded (b : Place m H) (d : Vec H) (hd : d ≠ 0) :
    ∃ j, 0 < rows b j d := by
  obtain ⟨j,ne⟩ := Function.ne_iff.mp hd
  change d j ≠ 0 at ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨.inr (.inl j),neg_pos.mpr h⟩
  exact ⟨.inr (.inr (.inl j)),h⟩

theorem feasible_iff {b : Place m H} {x : Vec H} :
    (∀ j, rows b j x ≤ rhs j) ↔
    (∀ j, 0 ≤ x j) ∧ Antitone x ∧ ∀ i, cost b i x ≤ 1 := by
  constructor
  · intro h
    refine ⟨fun j => neg_nonpos.mp (h (.inr (.inl j))),fun j k le => ?_,fun i => h (.inl i)⟩
    exact sub_nonpos.mp (h (.inr (.inr (.inr ⟨(j,k),le⟩))))
  rintro ⟨nn,dec,fit⟩ (i|j|j|p)
  · exact fit i
  · exact neg_nonpos.mpr (nn j)
  · apply le_trans _ (fit (b j))
    rw [cost_eq]
    have nonneg (k : Fin H) (_ : k ∈ univ) : 0 ≤ if b k = b j then x k else 0 := by
      split <;> simp [nn]
    simpa [rhs,rows,coord] using single_le_sum nonneg (mem_univ j)
  · exact sub_nonpos.mpr (dec p.property)

-- A rational projection fixing one preserves all active equations.
theorem rat_vertex {b : Place m H} {x : Vec H} (h : vertex (rows b) rhs x) :
    ∀ j, ∃ q : ℚ, x j = q := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ) ≠ 0)
  let y : Vec H := fun j => ↑(f (x j))
  have eq (i : Idx m H) : rows b i y = ↑(f (rows b i x)) := by
    rcases i with (i|j|j|p)
    · rw [rows,cost_eq,cost_eq,map_sum,Rat.cast_sum]
      apply sum_congr rfl
      intro j _
      split <;> simp [y]
    · change -y j = ↑(f (-x j))
      simp [y]
    · rfl
    · change y p.val.2 - y p.val.1 = ↑(f (x p.val.2 - x p.val.1))
      simp [y]
  have same : x = y := by
    apply sub_eq_zero.mp
    apply h.2
    intro j hj
    rw [map_sub,eq,hj]
    rcases j with (i|i|i|i) <;> simp [rhs,hf]
  exact fun j => ⟨_,congrFun same j⟩

def points (m H : ℕ) := ⋃ b : Place m H, {x | vertex (rows b) rhs x}

theorem points_finite (m H : ℕ) : (points m H).Finite :=
  Set.finite_iUnion (fun b => finite (rows b) rhs)

theorem points_rat (a : Place m H) (i : Fin m) {x : Vec H} (hx : x ∈ points m H) :
    (∃ q : ℚ, cost a i x = q) ∧ (∃ q : ℚ, mass H x = q) := by
  obtain ⟨b,h⟩ := Set.mem_iUnion.mp hx
  choose q he using rat_vertex (b := b) (x := x) h
  refine ⟨⟨∑ j, if a j = i then q j else 0,?_⟩,⟨∑ j, q j,?_⟩⟩
  · simp [cost_eq,he,apply_ite Rat.cast]
  · simp [mass_eq,he]

end Poly
end OrdinalSched
