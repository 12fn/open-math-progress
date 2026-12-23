import ValuesB1
import ValuesB2
import ValuesB3
import ValuesB4
import ValuesB5

open Finset

namespace DetectorPlacement

lemma bestB : ∀ g ∈ reps, ival 8 16 23 1 gB ≤ ival 8 16 23 1 g → g = gB := by
  unfold reps
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB0) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB1) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB2) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB3) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB4) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB5) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB6) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB7) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB8) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB9) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB10) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB11) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB12) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB13) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB14) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB15) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB16) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB17) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB18) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB19) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB20) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB21) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB22) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB23) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB24) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun _ => rfl, ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB26) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB27) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB28) (by rw [valB]; exact lt_irrefl _), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun h => absurd (h.trans_lt ltB29) (by rw [valB]; exact lt_irrefl _), ?_⟩
  exact fun _ h => absurd h List.not_mem_nil

end DetectorPlacement
