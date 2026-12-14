import D75
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


theorem sweep_spec {a b d t q r v : ℕ} (hi : 0 < i) (hj : j < m)
    (he : Events B j i a b) (hd : t+d = B)
    (hq : Tape B j t (intervalCount (i+t)) q Nat.Prime)
    (hr : Tape B j t (intervalCount (i+t)) r (fun z => z=v)) :
    ((sweep B m a b d q r).1.testBit ((2*B+1)*j+B) = true → intervalCount (i+B)=v) ∧
    ∀ k < B, (sweep B m a b d q r).2.testBit ((2*B+1)*j+k) = true →
      (intervalCount (i+k+1)).Prime := by
  induction d generalizing t q r with
  | zero =>
    have ht : t = B := by omega
    subst t
    exact ⟨tape_center (P:=fun z => z=v) hr le_rfl,fun k _ h => by simp [sweep] at h⟩
  | succ d ih =>
    let x := read (2*B+1) m a (t+1)
    let y := read (2*B+1) m b (2*t+1)
    have hx : Pins (2*B+1) m x := pins_mask _ _ _ 
    have hy : Pins (2*B+1) m y := pins_mask _ _ _
    have hv := advance hi hj he (show t < B by omega)
    have hq' := shift_tape hj hq hx hy hv
    have hr' := shift_tape hj hr hx hy hv
    have hh := ih (t:=t+1) (by omega) hq' hr'
    rw [sweep,show B-(d+1)=t by omega]
    refine ⟨hh.1,?_⟩
    intro k hk h
    rw [testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact hh.2 k hk h
    · obtain ⟨rfl,hh⟩ := mark_at hk (show t < B by omega) h
      exact tape_center hq' (by omega) hh

def seed (B C j : ℕ) := B + ((C &&& (2^20-1)) + (((C >>> 20) &&& (2^20-1))*j)/1024 +
  ((C >>> (40+9*j)) &&& 511))

def label (B C j : ℕ) :=
  if seed B C j - B ≤ seed B C (j+1) then 1 <<< (seed B C (j+1)-(seed B C j-B)) else 0


theorem seed_ge (B C j : ℕ) : B ≤ seed B C j := Nat.le_add_right ..

theorem label_spec {d : ℕ} (h : (label B C j).testBit d = true) :
    seed B C j+d-B = seed B C (j+1) := by
  have := seed_ge B C j
  unfold label at h
  split at h
  · rw [Nat.one_shiftLeft,testBit_two_pow,decide_eq_true_eq] at h
    omega
  · simp at h

end A239428.Batch
