import Original
import MarkSource
import MarkTarget
namespace Jeffs
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem deletion : Loss 9 8 source target := by
  have h : Onto source target drop9 := onto_of_image (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, omits (by decide +kernel),
    drop_morphism h, h, by decide +kernel, by decide +kernel, by decide +kernel,
    check (cert := certK) source_delta (by decide +kernel),
    fails (a := 0) target_delta (by decide +kernel)⟩

theorem marked_deletion : Loss 10 10 (mark source) (mark target) ∧
    0 ∈ mark source ∧ 0 ∈ mark target ∧ drop9 0 = 0 := by
  have h : Onto (mark source) (mark target) drop9 := onto_of_image (by decide +kernel)
  refine ⟨?_, by decide +kernel, by decide +kernel, rfl⟩
  exact ⟨by decide +kernel, by decide +kernel, omits (by decide +kernel),
    drop_morphism h, h, by decide +kernel, by decide +kernel, by decide +kernel,
    check (cert := marked certK) mark_source_delta (by decide +kernel),
    fails (a := 512) mark_target_delta (by decide +kernel)⟩

#print axioms deletion
#print axioms marked_deletion


end Jeffs
