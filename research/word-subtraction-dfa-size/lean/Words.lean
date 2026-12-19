import Counter
import Mathlib.Computability.DFA
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Subtraction

variable {α Q : Type}

/-- Every legal move must lead to a position that is not losing.
    The strict decrease excludes the empty move. -/
def losing (S : Finset (List α)) (w : List α) : Prop :=
  ∀ (u s : List α), s ∈ S → u ++ s = w → u.length < w.length → ¬ losing S u
termination_by w.length

def wins (S : Finset (List α)) : Language α := {w | ¬ losing S w}
def maxLen (S : Finset (List α)) : ℕ := S.sup List.length
def totalLen (S : Finset (List α)) : ℕ := S.sum List.length

theorem win_iff {S : Finset (List α)} (hs : [] ∉ S) (w : List α) :
    w ∈ wins S ↔ ∃ u s, s ∈ S ∧ u ++ s = w ∧ losing S u := by
  change ¬ losing S w ↔ _
  rw [losing]
  simp only [not_forall,not_not]
  constructor
  · rintro ⟨u,s,hm,h,_,hl⟩
    exact ⟨u,s,hm,h,hl⟩
  · rintro ⟨u,s,hm,rfl,hl⟩
    have hn : s ≠ [] := fun e => hs (e ▸ hm)
    exact ⟨u,s,hm,rfl,by simp [List.length_pos_iff.mpr hn],hl⟩

variable [DecidableEq α]

def family (a : α) (n : ℕ) := (rules n).image (fun j => List.replicate j a)
def unaryP (a : α) (n h : ℕ) := losing (family a n) (List.replicate h a)

theorem unaryPlay (a : α) {n : ℕ} (hn : n > 0) : Play n (unaryP a n) := by
  intro h
  unfold unaryP
  rw [losing]
  constructor
  · intro all s hs k eq
    have hpos := (ruleBounds hn hs).1
    apply all _ (List.replicate s a) (Finset.mem_image.mpr ⟨s,hs,rfl⟩)
    · rw [← List.replicate_add,eq]
    · simp only [List.length_replicate]
      omega
  · intro all u w hw eq _
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hw
    have hlen := congrArg List.length eq
    simp only [List.length_append,List.length_replicate] at hlen
    have hu : u = List.replicate u.length a := by
      apply List.append_cancel_right (bs := List.replicate s a)
      rw [eq,← List.replicate_add,hlen]
    exact hu.symm ▸ all s hs u.length hlen

theorem parameters (a : α) {n : ℕ} (hn : n > 0) :
    (family a n).Nonempty ∧ [] ∉ family a n ∧ (family a n).card ≤ 122 ∧
    maxLen (family a n) ≤ 200*n+40 ∧ totalLen (family a n) ≤ 122 * (200*n+40) := by
  have bounds : ∀ w ∈ family a n, 0 < w.length ∧ w.length ≤ 200*n+40 := by
    intro w hw
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hw
    rw [List.length_replicate]
    exact ruleBounds hn hs
  have hc : (family a n).card ≤ 122 := Finset.card_image_le.trans (ruleCard n)
  have hl := fun w hw => (bounds w hw).2
  refine ⟨(ruleNonempty n).image _,fun h => (Nat.lt_irrefl 0) (bounds [] h).1,hc,
    Finset.sup_le hl,?_⟩
  apply (Finset.sum_le_card_nsmul _ List.length _ hl).trans
  change (family a n).card * (200*n+40) ≤ _
  exact Nat.mul_le_mul_right _ hc

theorem dfaBound (a : α) {n : ℕ} (hn : n > 0) [Fintype Q]
    (M : DFA α Q) (hm : M.accepts = wins (family a n)) : 2^n ≤ Fintype.card Q := by
  let pos := fun r : Fin (2^n) => M.eval (List.replicate (200*(r.val*n)) a)
  have inj : Function.Injective pos := by
    intro r s he
    have equalP : ∀ d, unaryP a n (200*(r.val*n)+d) ↔ unaryP a n (200*(s.val*n)+d) := by
      intro d
      have acc : List.replicate (200*(r.val*n)+d) a ∈ M.accepts ↔
                 List.replicate (200*(s.val*n)+d) a ∈ M.accepts := by
        unfold pos at he
        rw [List.replicate_add,List.replicate_add,DFA.mem_accepts,DFA.mem_accepts]
        unfold DFA.eval at he ⊢
        rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,he]
      rw [hm] at acc
      exact not_iff_not.mp acc
    have hp := unaryPlay a hn
    apply Fin.ext
    rw [← counts hn hp _ r.isLt,← counts hn hp _ s.isLt]
    apply packCongr
    intro i _
    rw [← not_iff_not,← inputGate hn hp,← inputGate hn hp]
    unfold cell
    rw [Nat.mul_add,Nat.mul_add 200 (s.val*n),add_assoc,add_assoc (200*(s.val*n))]
    exact equalP _
  simpa using Fintype.card_le_of_injective pos inj

end Subtraction
