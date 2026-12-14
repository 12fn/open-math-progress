import Mathlib

/-!
# A259899: A formula for the modal height of Dyck paths

Sources: https://oeis.org/A259899, https://oeis.org/A080936, and
https://oeis.org/A265179 (the exact definition of the slope constant).
-/

namespace OMA.S_oeis_a259899

/-- A path is represented by its heights at times `0, ..., 2*n`. -/
def dyckHeightCount (n height : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun path : Fin (2 * n + 1) → Fin (n + 1) =>
    (path 0).val = 0 ∧
    (path (Fin.last (2 * n))).val = 0 ∧
    (∀ i : Fin (2 * n),
      (path i.castSucc).val + 1 = (path i.succ).val ∨
      (path i.succ).val + 1 = (path i.castSucc).val) ∧
    (∀ i, (path i).val ≤ height) ∧ (∃ i, (path i).val = height))).card

/-- The least height attaining the largest count, over heights `1` to `n`. -/
noncomputable def modalHeight (n : ℕ) : ℕ :=
  sInf {h : ℕ | 1 ≤ h ∧ h ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n h}

/-- The function on positive reals whose maximum defines A265179. -/
noncomputable def heightDensity (x : ℝ) : ℝ :=
  x * ∑' j : ℕ,
    let a := (j : ℝ) + 1
    a ^ 2 * (2 * a ^ 2 * x ^ 2 - 3) * Real.exp (-(a ^ 2 * x ^ 2))

end OMA.S_oeis_a259899


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6708e71104bc97231e2830a0a56f513a9058fe0d/reductions/oeis-a259899.R1.lean (via LTS Wiki)
namespace OMA.R_oeis_a259899_R1

open OMA.S_oeis_a259899

/-- Diagonalize the adjacency matrix of the path on heights zero through h.
Subtracting the two return counts selects a specified maximum height. -/
def H1 : Prop :=
  let F (n h : ℕ) : ℝ :=
    2 / ((h:ℝ)+2) * ∑ j ∈ Finset.range (h+1),
      let θ := Real.pi * ((j:ℝ)+1) / ((h:ℝ)+2)
      (Real.sin θ)^2 * (2 * Real.cos θ)^(2*n)
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    (dyckHeightCount n (k+1) : ℝ) = F n (k+1) - F n k

/-- After the first weak descent, the height counts in the row never rise. -/
def H2 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → i < j → j < n →
    dyckHeightCount n (i+1) ≤ dyckHeightCount n i →
    dyckHeightCount n (j+1) ≤ dyckHeightCount n j

/-- Only the centered second differences at the two neighbors of the
predicted mode enter these finite trigonometric tests. A tie favors the
smaller height. -/
def H3 : Prop :=
  let F (n h : ℕ) : ℝ :=
    2 / ((h:ℝ)+2) * ∑ j ∈ Finset.range (h+1),
      let θ := Real.pi * ((j:ℝ)+1) / ((h:ℝ)+2)
      (Real.sin θ)^2 * (2 * Real.cos θ)^(2*n)
  ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      (m : ℤ) = ⌊Real.sqrt (K^2*n+q) - 1⌋ ∧
      (∀ k : ℕ, k+2 = m → 2 * F n (k+1) < F n k + F n (k+2)) ∧
      (∀ k : ℕ, k+1 = m → m < n → F n k + F n (k+2) ≤ 2 * F n (k+1))

lemma least_peak {g : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (shape : ∀ i j, 1 ≤ i → i < j → j < n → g (i+1) ≤ g i → g (j+1) ≤ g j)
    (left : ∀ k, k+2 = m → g (k+1) < g (k+2))
    (right : ∀ k, k+1 = m → m < n → g (k+2) ≤ g (k+1)) :
    sInf {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → g k ≤ g j} = m := by
  have asc (i : ℕ) (hi : 1 ≤ i) (him : i < m) : g i < g (i+1) := by
    obtain ⟨t,ht⟩ : ∃ t, t+2 = m := ⟨m-2,by omega⟩
    have hl := left t ht
    by_cases he : i = t+1
    · simpa [he] using hl
    · by_contra! h
      exact (not_le_of_gt hl) (shape i (t+1) hi (by omega) (by omega) h)
  have desc (i : ℕ) (hi : m ≤ i) (hin : i < n) : g (i+1) ≤ g i := by
    obtain ⟨t,ht⟩ : ∃ t, t+1 = m := ⟨m-1,by omega⟩
    have hh : g (m+1) ≤ g m := by simpa [← ht] using right t ht (by omega)
    rcases eq_or_lt_of_le hi with rfl | lt
    · exact hh
    · exact shape _ _ hm lt hin hh
  have before (i : ℕ) (hi : 1 ≤ i) (him : i < m) : g i < g m := by
    have rising (j : ℕ) (hij : i < j) : j ≤ m → g i < g j := by
      induction j, hij using Nat.le_induction with
      | base => exact fun _ => asc i hi him
      | succ j hj ih => exact fun h => (ih (by omega)).trans (asc j (by omega) (by omega))
    exact rising m him le_rfl
  have after (i : ℕ) (hi : m ≤ i) : i ≤ n → g i ≤ g m := by
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hi ih => exact fun h => (desc i hi (by omega)).trans (ih (by omega))
  let T := {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → g k ≤ g j}
  have mem : m ∈ T := by
    refine ⟨hm,hmn,?_⟩
    intro k hk hkn
    rcases lt_or_ge k m with hl|hr
    · exact (before k hk hl).le
    · exact after k hr hkn
  change sInf T = m
  apply le_antisymm (Nat.sInf_le mem)
  have hs := Nat.sInf_mem (show T.Nonempty from ⟨m,mem⟩)
  by_contra! h
  exact (not_le_of_gt (before _ hs.1 h)) (hs.2.2 m hm hmn)

end OMA.R_oeis_a259899_R1
