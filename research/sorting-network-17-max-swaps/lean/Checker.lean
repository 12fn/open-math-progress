import Network

namespace Sort17

-- Bit s of initial i marks membership of wire i in subset s.
-- The proof uses the checked base and transition properties below.
def full : Nat := (1 <<< 131072) - 1
def stride (i : Wire) : Nat := 1 <<< i.val
def initial (i : Wire) : Nat :=
  let d := stride i
  (full / ((1 <<< d) + 1)) <<< d
def src (i : Wire) : Nat := full ^^^ initial i

-- Restricted to source lanes, the destination is active and sets just i.
def goodStep (i : Wire) : Bool :=
  let d := stride i
  ((full >>> d) &&& src i == src i) &&
  (List.finRange 17).all fun j =>
    (((initial j >>> d) &&& src i) ==
      (if j = i then src i else initial j &&& src i))

-- Eight planes representing 53 on every active lane.
def limit : List Nat := [full, 0, full, 0, full, full, 0, 0]

-- Compare source label plus newly appearing flags to destination label.
def goodEdge (es a : List Nat) (i : Wire) : Bool :=
  let d := stride i
  (gtMask (accumulate d es a) (a.map (· >>> d)) 0 &&& src i) == 0

def valid (gs : List Gate) (a : List Nat) : Bool :=
  let es := traceBits gs initial
  (full.testBit 0) &&
  ((List.finRange 17).all (fun j => !(initial j).testBit 0)) &&
  ((List.finRange 17).all goodStep) &&
  (a.length == 8) && (es.length == 71) &&
  (gtMask a limit 0 == 0) &&
  ((List.finRange 17).all (goodEdge es a))

theorem advance {i : Wire} {s : Nat} (h : goodStep i = true) (hs : (src i).testBit s = true) :
    full.testBit (stride i + s) = true ∧
      ∀ j, (initial j).testBit (stride i + s) =
        if j = i then true else (initial j).testBit s := by
  simp only [goodStep, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  constructor
  · have h1 := congrArg (fun n : Nat => n.testBit s) h.1
    simpa only [Nat.testBit_and, Nat.testBit_shiftRight, hs, Bool.and_true] using h1
  · intro j
    have h2 := congrArg (fun n : Nat => n.testBit s) (h.2 j (List.mem_finRange _))
    split_ifs at h2 ⊢ <;>
      simpa only [Nat.testBit_and, Nat.testBit_shiftRight, hs, Bool.and_true] using h2

theorem limitAt {s : Nat} (hs : full.testBit s = true) :
    readAt s limit = 53 := by simp [limit, readAt, bit, hs]

theorem capAt {a : List Nat} {s : Nat} (ha : a.length = 8)
    (h : gtMask a limit 0 = 0) (hs : full.testBit s = true) :
    readAt s a ≤ 53 := by
  have hv := gtCorrect s a limit 0 (by rw [ha]; rfl)
  rw [h, limitAt hs, Nat.zero_testBit] at hv
  exact Nat.le_of_not_gt (fun bad => Bool.false_ne_true (hv.mpr (Or.inl bad)))

theorem edgeAt {es a : List Nat} {s : Nat} {i : Wire} (ha : a.length = 8)
    (he : es.length = 71) (small : readAt s a ≤ 53)
    (h : goodEdge es a i = true) (hs : (src i).testBit s = true) :
    readAt s a + newly s (stride i + s) es ≤ readAt (stride i + s) a := by
  simp only [goodEdge, beq_iff_eq] at h
  have hx := congrArg (fun n : Nat => n.testBit s) h
  simp only [Nat.testBit_and, hs, Bool.and_true, Nat.zero_testBit] at hx
  have hv := gtCorrect s (accumulate (stride i) es a) (a.map (· >>> stride i)) 0
    (by rw [lenSum, List.length_map])
  rw [hx, readSum _ _ _ _ (by rw [ha, he]; omega), readShift] at hv
  exact Nat.le_of_not_gt (fun bad => Bool.false_ne_true (hv.mpr (Or.inl bad)))

theorem sound {gs : List Gate} {a : List Nat} (h : valid gs a = true)
    (p : Input) (hp : Function.Bijective p) : swaps gs p ≤ 53 := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨zero, start⟩, steps⟩, ha⟩, he⟩, cap⟩, edges⟩ := h
  have go : ∀ r : Nat, r ≤ 17 → ∃ s : Nat,
      full.testBit s = true ∧ Rep p r initial s ∧ tally r gs p ≤ readAt s a := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨0, zero, ?_, by rw [tallyZero]; omega⟩
      intro j
      rw [start j (List.mem_finRange _)]
      simp
    | succ r ih =>
      intro hr
      obtain ⟨s, hs, rep, prev⟩ := ih (by omega)
      obtain ⟨i, hi⟩ := hp.2 ⟨r, by omega⟩
      have si : (src i).testBit s = true := by
        have hi' := rep i
        rw [hi] at hi'
        simp at hi'
        simp [src, Nat.testBit_xor, hs, hi']
      obtain ⟨ht, move⟩ := advance (steps i (List.mem_finRange _)) si
      have next : Rep p (r+1) initial (stride i + s) := by
        intro j
        rw [move]
        split
        · subst j
          rw [hi]
          simp
        · rename_i ne
          have hj : (p j).val ≠ r := fun eq => ne (hp.1 ((Fin.ext eq).trans hi.symm))
          rw [rep]
          omega
      refine ⟨_, ht, next, ?_⟩
      have hed := edgeAt ha he (capAt ha cap hs) (edges i (List.mem_finRange _)) si
      rw [tallyStep rep next]
      omega
  obtain ⟨s, hs, _, hscore⟩ := go 17 (by decide)
  rw [tallyAll] at hscore
  exact Nat.le_trans hscore (capAt ha cap hs)

end Sort17
