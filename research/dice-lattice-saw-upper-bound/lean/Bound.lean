import Geometry

namespace Dice

variable {t : Tree} {n p q : Nat}

structure Correct (t : Tree) (n p q : Nat) : Prop where
  root : 0 < n
  init : (t.atRow 0).mem = [3]
  ok : ∀ i, i < n → valid moves t n p q i

theorem spec (hc : Correct t n p q) {i : Nat} (hi : i < n) :
    0 < (t.atRow i).weight ∧
    (∀ j ∈ (t.atRow i).mem, j < 126) ∧
    (∀ m ∈ moves, (t.atRow i).good t n m = true) ∧
    (moves.map ((t.atRow i).cost t)).sum * q ≤ (t.atRow i).weight * p := by
  have h := hc.ok i hi
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

def Covers (r : Row) (f : Pt → Pt) (H : Finset Pt) : Prop :=
  ∀ j ∈ r.mem, f (pt j) ∈ H

theorem advance (hc : Correct t n p q) {i : Nat} (hi : i < n)
    {f : Pt → Pt} {H : Finset Pt} (h : Covers (t.atRow i) f H)
    {m : Move} (hm : m ∈ moves) (openStep : (t.atRow i).blocked m = false) :
    (t.atRow i).child m < n ∧
    Covers (t.atRow ((t.atRow i).child m)) (f ∘ recenter m.turn) (insert (f 0) H) := by
  have a := (spec hc hi).2.2.1 m hm
  simp only [Row.good, openStep, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, bit_iff] at a
  refine ⟨a.1, ?_⟩
  intro j hj
  have hj' := (spec hc a.1).2.1 j hj
  have key := a.2 j hj
  have ub : m.pre j ≤ 126 := key.elim le_of_eq (fun he =>
    le_of_lt ((spec hc hi).2.1 _ he))
  rw [Function.comp_apply, ← lookup_eq hm hj' ub]
  rcases key with e|e
  · rw [e, board_zero]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (h _ e)

theorem bounded_sum {α : Type} (l : List α) (a b : α → Nat) (c d : Nat)
    (h : ∀ i ∈ l, a i * c ≤ b i * d) :
    (l.map a).sum * c ≤ (l.map b).sum * d := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact Nat.add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

def incoming (f : Pt → Pt) : Face := {f 0, f B, f C}

theorem next_incoming (f : Pt → Pt) (d : Turn) :
    incoming (f ∘ recenter d) = triangle (f 0) (both f d) := by
  simp only [incoming, triangle, both, Function.comp_apply, rec_zero, rec_back, rec_third]
  exact Finset.insert_comm _ _ _

theorem noninitial (k : Nat) {f : Pt → Pt} (hf : Chart f)
    {H : Finset Pt} {U : Finset Face} (hb : f B ∈ H) (hu : incoming f ∈ U) :
    count (k+1) (f 0) H U =
    (moves.map (fun m => term (count k) (f 0) H U (both f m.turn))).sum := by
  rw [in_chart k hf, (split_fan.map _).sum_eq, List.map_append,
      List.sum_append, List.map_map]
  have hz : triangle (f 0) (both f (C,B)) ∈ U := by
    unfold incoming at hu
    simp only [triangle, both]
    rwa [Finset.pair_comm (f C) (f B)]
  have z : (extras.map (fun d => term (count k) (f 0) H U (both f d))).sum = 0 := by
    simp only [extras, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term]
    simp [both] at hz
    simp [both, hb, hz]
  rw [z, zero_add]
  rfl

theorem cover_bound (hc : Correct t n p q) (k : Nat)
    {i : Nat} (hi : i < n) {f : Pt → Pt} (hf : Chart f)
    {H : Finset Pt} {U : Finset Face} (hb : f B ∈ H) (hu : incoming f ∈ U)
    (h : Covers (t.atRow i) f H) :
    count k (f 0) H U * q^k ≤ (t.atRow i).weight * p^k := by
  induction k generalizing i f H U with
  | zero => simpa [count] using Nat.succ_le_of_lt (spec hc hi).1
  | succ k ih =>
    rw [noninitial k hf hb hu, pow_succ, ← mul_assoc]
    have hterm : ∀ m ∈ moves, term (count k) (f 0) H U (both f m.turn) * q^k ≤
        (t.atRow i).cost t m * p^k := by
      intro m hm
      unfold term
      split
      · simp
      next legal =>
        have op : (t.atRow i).blocked m = false := by
          apply Bool.eq_false_iff.mpr
          intro bl
          rcases (bit_iff _ _).mp bl with e | e
          · have : m.dst < 6 :=
              of_decide_eq_true (List.all_eq_true.mp
                (show moves.all (fun x => decide (x.dst < 6)) by decide +kernel) m hm)
            omega
          · exact legal (.inl (h _ e))
        obtain ⟨hj, hj'⟩ := advance hc hi h hm op
        have aux := ih hj (hf.comp (rechart (move_mem hm)))
          (H := insert (f 0) H) (U := insert (triangle (f 0) (both f m.turn)) U)
          (by simp) (by rw [next_incoming]; simp) hj'
        simpa only [Function.comp_apply, rec_zero, Row.cost, op, Bool.false_eq_true,
          if_false, both] using aux
    refine le_trans (Nat.mul_le_mul_right q (bounded_sum moves _ _ _ _ hterm)) ?_
    rw [mul_right_comm, pow_succ, mul_comm (p^k) p, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (spec hc hi).2.2.2


theorem start_bound (hc : Correct t n p q) (k : Nat) (x : Pt) :
    count (k+1) x ∅ ∅ * q^k ≤ 12 * (t.atRow 0).weight * p^k := by
  have org : pt 3 = B := by decide +kernel
  have hterm : ∀ d ∈ dirs, term (count k) x ∅ ∅ (both (x + ·) d) * q^k ≤
      (t.atRow 0).weight * p^k := by
    intro d hd
    have h := cover_bound hc k hc.root ((shift_chart x).comp (rechart hd))
      (H := insert (x + 0) ∅) (U := insert (triangle (x + 0) (both (x + ·) d)) ∅)
      (by simp) (by rw [next_incoming]; simp)
      (by intro j hj; rw [hc.init] at hj; simp only [List.mem_singleton] at hj
          rw [hj,org]; simp)
    simpa [term, both] using h
  have h := bounded_sum dirs _ (fun _ => (t.atRow 0).weight) (q^k) (p^k) hterm
  have h0 := in_chart k (shift_chart x) ∅ ∅
  simp only [add_zero] at h0
  rw [h0]
  have e : (dirs.map (fun _ => (t.atRow 0).weight)).sum = 12 * (t.atRow 0).weight := by
    simp [dirs]; ring
  rwa [e] at h

theorem even_bound (hc : Correct t n p q) (k : Nat) :
    evenCount (k+1) * q^k ≤ 12 * (t.atRow 0).weight * p^k :=
  start_bound hc k 0

end Dice
