namespace A264946Proof
open PowerSeries
noncomputable section

def branchF (q : PowerSeries ℝ) : LSeries := laurentEmbed (hyperSeries.subst q)
def branchH (q : PowerSeries ℝ) : LSeries := laurentEmbed (hyperTheta.subst q)
lemma alpha_system :
    laurentTheta (branchF alphaPull)=pullJ0 laurentT*branchH alphaPull ∧
    laurentTheta (branchH alphaPull)=pullJ0 laurentT*pullK0 laurentT*(branchH alphaPull+2/9*branchF alphaPull) := by
  have hq : alphaPull≠0 := fun h => laurent_alpha_nonzero (by simp [h])
  simpa only [branchF,branchH,laurent_alpha_J,laurent_alpha_K] using laurent_hyper_system alphaPull alphaPull_constant hq
lemma beta_system :
    laurentTheta (branchF betaPull)=pullJ1 laurentT*branchH betaPull ∧
    laurentTheta (branchH betaPull)=pullJ1 laurentT*pullK1 laurentT*(branchH betaPull+2/9*branchF betaPull) := by
  have hq : betaPull≠0 := fun h => laurent_beta_nonzero (by simp [h])
  simpa only [branchF,branchH,laurent_beta_J,laurent_beta_K] using laurent_hyper_system betaPull betaPull_constant hq
end
end A264946Proof
