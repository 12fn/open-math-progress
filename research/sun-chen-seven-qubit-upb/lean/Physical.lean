import Basis
namespace UPB
noncomputable section
open scoped InnerProductSpace
open scoped ComplexConjugate

abbrev Qubit := ℂ × ℂ
abbrev Space (s : List ℕ) := EuclideanSpace ℂ (Fin s.length → Bool)

def coord (v : Qubit) (b : Bool) := if b then v.1 else v.2

def tensor (s : List ℕ) (v : ℕ → Qubit) : Space s :=
  WithLp.toLp 2 fun x => ∏ i, coord (v (s.get i)) (x i)

def ip (u v : Qubit) : ℂ := conj u.1 * v.1 + conj u.2 * v.2

lemma product_inner (s : List ℕ) (u v : ℕ → Qubit) :
    ⟪tensor s u, tensor s v⟫_ℂ = (s.map fun c => ip (u c) (v c)).prod := by
  rw [PiLp.inner_apply]
  have h : (s.map fun c => ip (u c) (v c)).prod =
      ∏ i : Fin s.length, ∑ b : Bool,
        conj (coord (u (s.get i)) b) * coord (v (s.get i)) b := by
    rw [← List.prod_ofFn]
    conv => lhs; rw [← List.ofFn_get s, List.map_ofFn]
    simp [coord, ip, Function.comp_def]
  rw [h, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [tensor, RCLike.inner_apply, Finset.prod_mul_distrib, mul_comm]

def entry (a : Axes) (i : Row) (c : ℕ) : Qubit :=
  ((ray a c i).1, (ray a c i).2)
def psi (a : Axes) (s : List ℕ) (i : Row) := tensor s (entry a i)

lemma psi_gram (a : Axes) (s : List ℕ) (i j : Row) :
    ⟪psi a s i, psi a s j⟫_ℂ = (gram a s i j : ℂ) := by
  simp [psi, product_inner, gram, entry, ip, dot, Function.comp_def]

theorem basis_property (a : Axes) (fa : faithful a = true) (o : orthogonal a = true) :
    (∀ i j : Row, i ≠ j → ⟪psi a sites i, psi a sites j⟫_ℂ = 0) ∧
    (∀ x : ℕ → Qubit, (∀ c ∈ sites, x c ≠ 0) →
      ∃ i, ⟪psi a sites i, tensor sites x⟫_ℂ ≠ 0) := by
  constructor
  · intro i j ne
    simp only [orthogonal, allRows, List.all_eq_true, List.mem_finRange, forall_const,
      Bool.or_eq_true, beq_iff_eq] at o
    rw [psi_gram, (o i j).resolve_left ne, Int.cast_zero]
  · intro x hx
    obtain ⟨i,h⟩ := unextendible a fa x hx
    refine ⟨i, ?_⟩
    rw [psi, product_inner]
    apply List.prod_ne_zero
    intro he
    obtain ⟨c,hc,z⟩ := List.mem_map.mp he
    apply h c hc
    simpa [ip, entry, ev, mul_comm] using z

theorem both_bases (a : Axes) (ha : a = good ∨ a = bad) :
    (∀ i, psi a sites i ≠ 0) ∧
    (∀ i j : Row, i ≠ j → ⟪psi a sites i, psi a sites j⟫_ℂ = 0) ∧
    (∀ x : ℕ → Qubit, (∀ c ∈ sites, x c ≠ 0) →
      ∃ i, ⟪psi a sites i, tensor sites x⟫_ℂ ≠ 0) := by
  have h := bases
  simp only [Bool.and_eq_true] at h
  have ho : faithful a = true ∧ orthogonal a = true := by
    rcases ha with rfl | rfl
    · exact ⟨h.1.1.1, h.1.2⟩
    · exact ⟨h.1.1.2,h.2⟩
  refine ⟨?_, basis_property a ho.1 ho.2⟩
  have check : allRows.all (fun i => gram a sites i i != 0) = true := by
    rcases ha with rfl | rfl <;> decide +kernel
  intro i z
  have nz := List.all_eq_true.mp check i (List.mem_finRange i)
  have zero := psi_gram a sites i i
  rw [z, inner_zero_right] at zero
  simp at nz zero
  apply nz; exact_mod_cast zero.symm

def inputs (s : List ℕ) (w : List ℤ) (i : Row) :=
  (weight w i : ℂ) • psi good s i

theorem all_protocols (s : List ℕ) (hs : s ∈ four) :
    ∃ w, (∀ i, 0 < weight w i) ∧
    ∃ (y : Row → EuclideanSpace ℂ (Outcomes Row))
      (V : (lin (inputs s w)).range →ₗᵢ[ℂ] EuclideanSpace ℂ (Outcomes Row)),
      (∀ c, V ((lin (inputs s w)).rangeRestrict c) = lin y c) ∧
      (∀ ω i j, i ≠ j → y i ω ≠ 0 → y j ω ≠ 0 →
        ⟪psi good (side s) i, psi good (side s) j⟫_ℂ = 0) := by
  obtain ⟨w, hw, y, _, zero, iso⟩ := simultaneous s hs
  obtain ⟨V,hV⟩ := iso _ (inputs s w) (by
    intro i j
    simp [inputs, inner_smul_left, inner_smul_right, psi_gram, first, mul_assoc, mul_left_comm])
  refine ⟨w, hw, y, V, hV, ?_⟩
  intro ω i j ne hi hj
  rw [psi_gram]
  have h : (second s i j : ℝ) = 0 := zero ω i j ne hi hj
  unfold second at h
  exact_mod_cast h
end
end UPB
#print axioms UPB.both_bases
#print axioms UPB.all_protocols
