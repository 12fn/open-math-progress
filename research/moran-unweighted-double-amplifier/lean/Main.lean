import Sound
import Graph
import Birth
import Death

open Filter Topology
namespace Moran
noncomputable section

def witness := data.graph

theorem layout (i : Site) : witness.deg i ≤ 3 ∧
    ∀ j, witness.adj i j = (forward i.val j.val || forward j.val i.val) := by
  have h := (Input.sites_all _).mp layout_checked i
  simp only [Bool.and_eq_true, decide_eq_true_eq, Input.sites_all, beq_iff_eq] at h
  unfold witness
  rw [Input.degree graph_checked]
  exact h

#print axioms layout

theorem lower (bd : Bool) : witness.Cert bd Input.scale (data.mat bd) 1 := by
  apply Input.certified bd graph_checked
  cases bd
  · exact checked_dB
  · exact checked_Bd

theorem improvement (bd : Bool) :
    ∀ᶠ r : ℝ in 𝓝 1, 1 < r → K.rho bd r < witness.rho bd r := by
  apply Net.amplify (lower bd) (hi bd)
  unfold witness
  rw [Kmass,KW,Input.totals,Input.wt_total bd graph_checked]
  cases bd
  · rw [mass_dB,weight_dB]
    norm_num [Input.scale,upper]
  · rw [mass_Bd,weight_Bd]
    norm_num [Input.scale,upper]

theorem simultaneous :
    witness.Valid ∧ witness.Connected ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 1 < r → r < 1 + ε →
      K.rho true r < witness.rho true r ∧ K.rho false r < witness.rho false r := by
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp
    ((improvement true).and (improvement false))
  refine ⟨(lower true).valid,(lower true).connected,ε,hε,?_⟩
  intro r hr hr'
  have b := hh (y := r) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hr)]; linarith)
  exact ⟨b.1 hr,b.2 hr⟩

#print axioms simultaneous
end
end Moran
