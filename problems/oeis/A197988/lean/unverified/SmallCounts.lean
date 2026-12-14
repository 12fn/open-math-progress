import CanonicalOne
import PentagonInvariant
import Two0
import Two1
import Two2

namespace OMA.S_oeis_a197988
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

lemma two0_pentagonEdges : pentagonEdgeCount Two0.sample=2 := by
  unfold pentagonEdgeCount
  change (Finset.univ.filter (fun d => (orbit (Two0.sampleTurn*Two0.sampleFlip) d).card=5 ∧
    (orbit (Two0.sampleTurn*Two0.sampleFlip) (Two0.sampleFlip d)).card=5)).card=2
  simp_rw [Two0.face_orbit_table]
  decide +kernel

lemma two2_pentagonEdges : pentagonEdgeCount Two2.sample=0 := by
  unfold pentagonEdgeCount
  change (Finset.univ.filter (fun d => (orbit (Two2.sampleTurn*Two2.sampleFlip) d).card=5 ∧
    (orbit (Two2.sampleTurn*Two2.sampleFlip) (Two2.sampleFlip d)).card=5)).card=0
  simp_rw [Two2.face_orbit_table]
  decide +kernel

def threeTwoClasses : Fin 3 → Classes (boundary 2) :=
  ![Quot.mk _ ⟨Two0.sample,Two0.sample_isPatch⟩,
    Quot.mk _ ⟨Two1.sample,Two1.sample_isPatch⟩,
    Quot.mk _ ⟨Two2.sample,Two2.sample_isPatch⟩]

lemma threeTwoClasses_injective : Function.Injective threeTwoClasses := by
  have h01 : threeTwoClasses 0≠threeTwoClasses 1 := by
    intro h
    have hh := congrArg (classSize (boundary 2)) h
    change (54:ℕ)=48 at hh
    omega
  have h12 : threeTwoClasses 1≠threeTwoClasses 2 := by
    intro h
    have hh := congrArg (classSize (boundary 2)) h
    change (48:ℕ)=54 at hh
    omega
  have h02 : threeTwoClasses 0≠threeTwoClasses 2 := by
    intro h
    have hh := congrArg (classPentagonEdgeCount (boundary 2)) h
    change pentagonEdgeCount Two0.sample=pentagonEdgeCount Two2.sample at hh
    rw [two0_pentagonEdges,two2_pentagonEdges] at hh
    omega
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact False.elim (h01 hab)
    | exact False.elim (h01 hab.symm)
    | exact False.elim (h12 hab)
    | exact False.elim (h12 hab.symm)
    | exact False.elim (h02 hab)
    | exact False.elim (h02 hab.symm)

lemma three_le_card_classes_two [Finite (Classes (boundary 2))] :
    3≤Nat.card (Classes (boundary 2)) := by
  simpa using Nat.card_le_card_of_injective threeTwoClasses threeTwoClasses_injective

end OMA.S_oeis_a197988
