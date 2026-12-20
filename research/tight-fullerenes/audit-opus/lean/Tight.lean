import Sphere
namespace Fullerene
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

macro "localCheck" : tactic => `(tactic| (
  simp (disch := omega) only [Valid, descent, corners, List.rotate_cons_succ, List.rotate_zero,
    List.nil_append, List.cons_append, List.zip_cons_cons, List.zip_nil_left,
    List.forall_mem_cons, List.forall_mem_nil, turn, below, level,
    List.nodup_cons, List.mem_cons, List.length_cons, List.length_nil,
    List.nodup_nil, List.not_mem_nil, Prod.mk.injEq, forall_const, false_implies,
    and_true, true_and, or_false, false_or, r0, r1, r234, r5, r6, mid, s0, s1, s234, s5, s6,
    Nat.reduceAdd, if_false, if_true]
  try simp (disch := omega) [r0, r1, r234, r5, r6, mid, s0, s1, s234, s5, s6, List.rotate_cons_succ]
  repeat' apply And.intro
  all_goals omega
))

theorem interior (p i : Nat) (a : 13 ≤ i) (b : i+13 ≤ p) : Valid (R p) (p+1) i := by
  localCheck

theorem nearLeft (p i : Nat) (hp : 26 ≤ p) (hi : i ≤ 12) : Valid (R p) (p+1) i := by
  interval_cases i <;> localCheck

theorem nearRight (p j : Nat) (hp : 26 ≤ p) (hj : j ≤ 12) :
    Valid (R p) (p+1) (p-j) := by
  interval_cases j <;> localCheck

theorem small :
    ∀ p < 26, p = 11 ∨ 13 ≤ p →
      Weight (R p) (p+1) = 3 * (2*p-2) ∧ ∀ i < p+1, Valid (R p) (p+1) i := by
  decide +kernel

theorem prefixWeight (p i : Nat) (_hp : 26 ≤ p) (a : 7 ≤ i) (b : i+6 ≤ p) :
    Weight (R p) i + 6 = 6 * i := by
  induction i, a using Nat.le_induction with
  | base =>
    simp (disch := omega) [Weight, r0, r1, r234, r5, r6]
  | succ i hi ih =>
    have prev := ih (by omega)
    rw [Weight, mid p i hi (by omega)]
    simp only [List.length_cons, List.length_nil]
    omega

theorem fullWeight (p : Nat) (hp : 26 ≤ p) :
    Weight (R p) (p+1) = 3 * (2*p-2) := by
  have h := prefixWeight p (p-6) hp (by omega) (by omega)
  rw [show p+1 = p-6+7 by omega]
  simp (disch := omega) [Weight, s6, s5, s234, s1, s0]
  omega

theorem construction (p : Nat) (ok : p = 11 ∨ 13 ≤ p) :
    Weight (R p) (p+1) = 3 * (2*p-2) ∧ ∀ i < p+1, Valid (R p) (p+1) i := by
  by_cases h : p < 26
  · exact small p h ok
  have hp : 26 ≤ p := by omega
  refine ⟨fullWeight p hp, ?_⟩
  intro i hi
  by_cases a : i ≤ 12
  · exact nearLeft p i hp a
  by_cases b : i+13 ≤ p
  · exact interior p i (by omega) b
  have hr := nearRight p (p-i) hp (by omega)
  rwa [show p-(p-i) = i by omega] at hr

theorem tight_fullerene (n : Nat) (even : Even n) (min : 20 ≤ n) (except : n ≠ 22) :
    TightAt n := by
  obtain ⟨m, hm⟩ := even
  obtain ⟨w, v⟩ := construction (m+1) (by omega)
  exact certify (by omega) (by omega) (by omega) v

#print axioms tight_fullerene
end Fullerene
