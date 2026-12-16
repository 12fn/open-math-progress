import D80
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


theorem rows_spec {s : ℕ} (hs : Valid i s) (hi : k ≤ i) (t : ℕ) :
    ((rows s k).1.testBit t = true → ∃ r ≤ k, r ∈ reps (i+t+1)) ∧
    ((rows s k).2.testBit t = true → 1 < a (i+t+1)) := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    specialize ih (by omega)
    rw [rows]
    split
    · rename_i hk
      simp only [testBit_or,testBit_and,Bool.or_eq_true,Bool.and_eq_true]
      constructor
      · rintro (h | h)
        · obtain ⟨r,hr,he⟩ := ih.1 h
          exact ⟨r,by omega,he⟩
        · exact ⟨k+1,le_rfl,row_at hs hi hk h⟩
      · rintro (h|⟨h,h'⟩)
        · exact ih.2 h
        obtain ⟨r,hr,he⟩ := ih.1 h
        exact Finset.one_lt_card.mpr ⟨r,he,k+1,row_at hs hi hk h',by omega⟩
    · refine ⟨?_,ih.2⟩
      intro h
      obtain ⟨r,hr,he⟩ := ih.1 h
      exact ⟨r,by omega,he⟩

def lower (i B m : ℕ) :=
  pack (2*B+1) (fun j => chunk i (B*m+1) >>> (B*j)) m

def upper (i B m : ℕ) :=
  pack (2*B+1) (fun j => chunk (2*i) (2*(B*m)+1) >>> (2*(B*j))) m

theorem events_at (hi : 5000 ≤ i) (hl : B*m ≤ 1000000)
    (hu : i+B*m ≤ 8400000) (hj : j < m) :
    Events B j (i+B*j) (lower i B m) (upper i B m) := by
  intro t ht
  have hh := Nat.mul_le_mul_left B hj
  rw [Nat.mul_succ] at hh
  constructor
  · rw [lower,read_pack _ hj (by omega),testBit_shiftRight,
      chunk_spec hi (by omega) (by omega) (by omega)]
    rw [show i+(B*j+(t+1))=i+B*j+t+1 by omega]
  · rw [upper,read_pack _ hj (by omega),testBit_shiftRight,
      chunk_spec (by omega) (by omega) (by omega) (by omega)]
    rw [show 2*i+(2*(B*j)+(2*t+1))=2*(i+B*j+t)+1 by omega]

end A239428.Batch
