import ValuesA1
import ValuesA2
import ValuesA3
import ValuesA4
import ValuesA5

open Finset

namespace DetectorPlacement

lemma bestA : ∀ g ∈ reps, ival 5 19 8 16 gA ≤ ival 5 19 8 16 g → g = gA := by
  unfold reps
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA0) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA1) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA2) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA3) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA4) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA5) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA6) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA7) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA8) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA9) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA10) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA11) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA12) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA13) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA14) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA15) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA16) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA17) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA18) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA19) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA20) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA21) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA22) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun _ => rfl, ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA24) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA25) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA26) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA27) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA28) (by rw [valA]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltA29) (by rw [valA]; exact lt_irrefl _), ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

end DetectorPlacement
