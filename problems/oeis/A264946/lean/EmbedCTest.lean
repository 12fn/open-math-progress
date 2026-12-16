import AsymptoticBase
namespace A264946Proof
open PowerSeries
noncomputable section
lemma laurentEmbed_C (r : ℝ) : laurentEmbed (C r)=algebraMap ℝ LSeries r := by
  change HahnSeries.ofPowerSeries ℤ ℝ (C r)=_
  rw [HahnSeries.ofPowerSeries_C,LaurentSeries.algebraMap_apply]

end
end A264946Proof
