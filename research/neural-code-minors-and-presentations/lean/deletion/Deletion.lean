import Reduced
import MarkCopies
import IsoMark
import IsoTarget
namespace Jeffs
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
theorem iso_loss : Iso target copies ∧ Great 9 copies ∧ ¬Great 8 target :=
  ⟨target_iso, check (cert := certB) copies_delta (by decide +kernel),
   deletion.2.2.2.2.2.2.2.2.2⟩

theorem marked_iso_loss : Iso (mark target) (mark copies) ∧ Great 10 (mark copies) ∧
    ¬ Great 10 (mark target) :=
  ⟨mark_target_iso, check (cert := marked certB) mark_copies_delta (by decide +kernel),
   marked_deletion.1.2.2.2.2.2.2.2.2.2⟩

#print axioms iso_loss
#print axioms marked_iso_loss

#print axioms deletion
#print axioms marked_deletion

end Jeffs
