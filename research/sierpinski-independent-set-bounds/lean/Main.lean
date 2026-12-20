import Count

open Finset Filter Topology Real
noncomputable section
namespace Gasket

def normalized (A : Type) [DecidableEq A] [Fintype A] (n : ℕ) :=
  log (count A n) / (Fintype.card (V A n) : ℝ)

theorem for_corner {A : Type} [DecidableEq A] [Fintype A] (hq : 1 < (Fintype.card A : ℝ))
    (i : A) :
    ∃ z : ℝ, Tendsto (normalized A) atTop (𝓝 z) ∧
    ∀ m : ℕ, 0 < m →
      bound m (pinned (A := A) m) (alpha (pinned m) i) ≤ z ∧
      z ≤ bound m (pinned (A := A) m) (zeta (pinned m) i) := by
  obtain ⟨z,hz,hb⟩ := entropy hq base_good i
  refine ⟨z,?_,?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [normalized,vertex_count,count_total,positive_stages]
    exact hz
  · rintro (_|m) hm
    · omega
    rw [positive_stages]
    exact hb m

/-- Chang, Chen and Yan, arXiv:1103.2203, (7.1)-(7.2), journal (42)-(43).
The convergence assertion uses the actual vertex count and unrestricted independent sets.
All four counts on the right and left are for specified corner patterns. -/
theorem chang_chen_yan (d : ℕ) (hd : 0 < d) :
    ∃ z : ℝ, Tendsto (fun n => log (count (Fin (d+1)) n) /
      (Fintype.card (V (Fin (d+1)) n) : ℝ)) atTop (𝓝 z) ∧
    ∀ m : ℕ, 0 < m → ∀ i : Fin (d+1),
      let f := pinned (A := Fin (d+1)) m ∅
      let g := pinned m {i}
      let s := pinned m (univ.erase i)
      let t := pinned (A := Fin (d+1)) m univ
      let N := (d : ℝ) + 1
      2 * log f / N^(m+1) + log (1 + (g / f)^2) / N^m ≤ z ∧
      z ≤ 2 * log f / N^(m+1) + log (1 + (t / s)^2) / N^m := by
  have hq : 1 < (Fintype.card (Fin (d+1)) : ℝ) := by simp [hd]
  obtain ⟨z,hz,_⟩ := for_corner hq 0
  refine ⟨z,hz,?_⟩
  intro m hm i
  obtain ⟨y,hy,hb⟩ := for_corner hq i
  have he := tendsto_nhds_unique hz hy
  subst y
  simpa only [bound,alpha,zeta,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hb m hm

/-- Positivity, nesting, and an explicit width bound for the graph counts. -/
theorem accuracy {A : Type} [DecidableEq A] [Fintype A]
    (hq : 1 < (Fintype.card A : ℝ)) (i : A) (m : ℕ) (hm : 0 < m) :
    let w := pinned (A := A) m
    let v := pinned (A := A) (m+1)
    (∀ s, 0 < w s) ∧
    bound m w (alpha w i) ≤ bound (m+1) v (alpha v i) ∧
    bound (m+1) v (zeta v i) ≤ bound m w (zeta w i) ∧
    bound m w (zeta w i) - bound m w (alpha w i) ≤
      log 2 / (Fintype.card A : ℝ)^m := by
  have h : Good (pinned (A := A) m) := by
    cases m with
    | zero => omega
    | succ k => rw [positive_stages]; exact good_seq base_good k
  dsimp only
  rw [pinned_step m]
  refine ⟨h.pos, lower_step hq m h i, upper_step hq m h i, ?_⟩
  have hl := (gap (m := m) (w := pinned (A := A) m) (alpha_pos h i).le
    ((alpha_le_zeta h i).trans (zeta_le h i))).1
  have hu := (gap (m := m) (w := pinned (A := A) m) (zeta_pos h i).le (zeta_le h i)).2
  linarith

#print axioms chang_chen_yan
#print axioms accuracy
end Gasket
