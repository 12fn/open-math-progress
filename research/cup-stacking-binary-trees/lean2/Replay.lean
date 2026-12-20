import Export

namespace Cup

def line (t : ℕ) : V := List.replicate t false
@[simp] theorem line_zero : line 0 = [] := rfl
@[simp] theorem line_succ (t : ℕ) : line (t+1) = false :: line t := List.replicate_succ
@[simp] theorem line_len (t : ℕ) : (line t).length = t := List.length_replicate

def A (h t : ℕ) := Solvable h (line t)

namespace CT
def empty : ℕ → CT
  | 0 => node 0 nil nil
  | h+1 => node 0 (empty h) (empty h)

theorem empty_ok (h : ℕ) : Full h (empty h) ∧ (empty h).get = 0 := by
  induction h with
  | zero =>
    refine ⟨by simp [empty, Full], ?_⟩
    funext p
    match p with
    | [] | false :: _ | true :: _ => rfl
  | succ h ih =>
    refine ⟨⟨ih.1, ih.1⟩, ?_⟩
    funext p
    match p with
    | [] | false :: _ | true :: _ => simp [empty, get, ih.2]

def host (m : ℕ) : ℕ → CT
  | 0 => full m
  | l+1 => node 1 (host m l) (empty (m+l))

theorem host_ok (m l : ℕ) : Full (m+l) (host m l) ∧ (host m l).get = stem l (init m) := by
  induction l with
  | zero => exact ⟨full_Full m, full_get m⟩
  | succ l ih =>
    refine ⟨⟨ih.1, (empty_ok _).1⟩, ?_⟩
    funext p
    match p with
    | [] | false :: _ | true :: _ => simp [host, get, ih.2, stem, glue, (empty_ok _).2]

def readyB : CT → ℕ → Bool
  | nil, _ => true
  | node n l r, d => (n == 0 || n == d) && l.readyB (d+1) && r.readyB (d+1)

theorem readyB_ok (t : CT) (d : ℕ) (h : t.readyB d = true) : Ready d t.get := by
  induction t generalizing d with
  | nil => intro p hp; exact (hp rfl).elim
  | node n l r il ir =>
    simp only [readyB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    intro p hp
    match p with
    | [] => exact h.1.1.resolve_left hp
    | false :: p => simpa [get, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using il _ h.1.2 p hp
    | true :: p => simpa [get, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ir _ h.2 p hp

end CT

def checkZ (m l c : ℕ) (ms : List (V × V)) : Bool :=
  decide (l < c) && match CT.run (CT.host m l) ms with
  | some t => t.readyB (c-l)
  | none => false

theorem checkZ_sound (m l c : ℕ) (ms : List (V × V)) (h : checkZ m l c ms = true) :
    Z m l c := by
  simp only [checkZ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl,h⟩ := h
  split at h
  · rename_i t e
    have r := (CT.run_sound (CT.host_ok _ _).1 e).2
    rw [(CT.host_ok m l).2] at r
    exact ⟨hl, _, r, t.readyB_ok _ h⟩
  · contradiction

def checkA (h t : ℕ) (ms : List (V × V)) : Bool :=
  decide (t ≤ h) && match CT.run (CT.full h) ms with
  | some a => (a.get (line t) == 2^(h+1)-1) && (a.set (line t) 0).allZero
  | none => false

theorem checkA_sound (h t : ℕ) (ms : List (V × V)) (hc : checkA h t ms = true) :
    A h t := by
  simp only [checkA, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨ht,hc⟩ := hc
  have hl : (line t).length ≤ h := by simpa using ht
  split at hc
  · rename_i a e
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hf, r⟩ := CT.run_sound (CT.full_Full h) e
    have hz := CT.allZero_get hc.2
    rw [hf.get_set _ hl] at hz
    have he : a.get = solved h (line t) := by
      funext q
      by_cases hq : q = line t
      · subst q; simp [solved,hc.1]
      · simpa [upd,solved,hq] using hz q
    rw [CT.full_get, he] at r
    exact ⟨hl,r⟩
  · contradiction

end Cup
