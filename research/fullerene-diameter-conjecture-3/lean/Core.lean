import G1_2
import G2_4
namespace Fullerene

theorem core_refutation : ¬ Additivity := by
  intro h
  have e := h 1 1 2 2 14 14 28 (by decide) (by decide) (by decide) (by decide)
    G1_2.result G1_2.result G2_4.result
  omega

end Fullerene
#print axioms Fullerene.core_refutation
