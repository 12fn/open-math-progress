import Exact

namespace Subtraction

variable {α Q : Type} [DecidableEq α] [Fintype Q]

def cycleLen (n : ℕ) := 200*n*2^n

theorem sharpLower (a : α) {n : ℕ} (hn : 0 < n)
    (M : DFA α Q) (hm : M.accepts = wins (family a n)) :
    41 + cycleLen n ≤ Fintype.card Q := by
  let pos := fun k : Fin (41 + cycleLen n) => M.eval (List.replicate k.val a)
  have sep : ∀ i j, i < j → pos i ≠ pos j := by
    intro i j lt he
    have hij : i.val < j.val := lt
    have per : Repeats (unaryP a n) i.val (j.val-i.val) := by
      intro k hk
      have acc : List.replicate k a ∈ M.accepts ↔
                 List.replicate (k+(j.val-i.val)) a ∈ M.accepts := by
        have e : ∀ d, List.replicate (i.val+d) a ∈ M.accepts ↔
                   List.replicate (j.val+d) a ∈ M.accepts := by
          intro d
          unfold pos at he
          rw [List.replicate_add,List.replicate_add,DFA.mem_accepts,DFA.mem_accepts]
          unfold DFA.eval at he ⊢
          rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,he]
        specialize e (k-i.val)
        rwa [show i.val + (k-i.val) = k by omega,
          show j.val + (k-i.val) = k+(j.val-i.val) by omega] at e
      rw [hm] at acc
      exact not_iff_not.mp acc
    have hp := unaryPlay a hn
    have hlo := exactStart hn hp (by omega) per
    have hd : cycleLen n ≤ j.val - i.val :=
      Nat.le_of_dvd (by omega) (periodDvd hn hp per)
    omega
  have inj : Function.Injective pos := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (sep _ _ h he).elim
    · exact h
    · exact (sep _ _ h he.symm).elim
  simpa using Fintype.card_le_of_injective pos inj

/-- A letter different from a blocks every deletion across it. -/
theorem reset (a x : α) (hx : x ≠ a) (w : List α) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    losing (family a n) ((w++[x]) ++ List.replicate k a) ↔ unaryP a n k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [losing,unaryPlay a hn k]
    constructor
    · intro hl s hs j hj pj
      have pos := (ruleBounds hn hs).1
      apply hl ((w++[x]) ++ List.replicate j a) (List.replicate s a)
        (Finset.mem_image.mpr ⟨s,hs,rfl⟩)
      · rw [List.append_assoc,← List.replicate_add,hj]
      · simp only [List.length_append,List.length_replicate]; omega
      · exact (ih j (by omega)).mpr pj
    · intro hl u v hv e _ pu
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv
      have pos := (ruleBounds hn hs).1
      have le : s ≤ k := by
        by_contra! gt
        rw [show s = (s-k-1+1)+k by omega,List.replicate_add,List.replicate_add,
          ← List.append_assoc,← List.append_assoc] at e
        have bad := List.append_cancel_right e
        have rev := congrArg List.reverse bad
        simp [List.reverse_append,Ne.symm hx] at rev
      have eq : k-s+s = k := by omega
      have ueq : u = (w++[x]) ++ List.replicate (k-s) a := by
        apply List.append_cancel_right (bs := List.replicate s a)
        rw [e,List.append_assoc ((w++[x])),← List.replicate_add,eq]
      rw [ueq] at pu
      exact hl s hs _ eq ((ih _ (by omega)).mp pu)

def advance (n : ℕ) (hn : 0 < n) (s : Fin (41 + cycleLen n)) : Fin (41 + cycleLen n) :=
  if h : s.val+1 < 41 + cycleLen n then ⟨s.val+1,h⟩ else
    ⟨41,by
      unfold cycleLen
      have : 0 < 200*n*2^n := by positivity
      omega⟩

def chain (a : α) (n : ℕ) (hn : 0 < n) : DFA α (Fin (41 + cycleLen n)) where
  start := ⟨0,by omega⟩
  step s x := if x = a then advance n hn s else ⟨0,by omega⟩
  accept := {s | ¬unaryP a n s.val}

theorem sharpUpper (a : α) {n : ℕ} (hn : 0 < n) :
    (chain a n hn).accepts = wins (family a n) := by
  have per : Repeats (unaryP a n) 41 (cycleLen n) := exactPeriod hn (unaryPlay a hn)
  have adv : ∀ s k, unaryP a n ((advance n hn s).val+k) ↔ unaryP a n (s.val+(1+k)) := by
    intro s k
    unfold advance
    split
    · simp only [add_assoc]
    · rw [show s.val+(1+k) = 41+k+cycleLen n by omega]
      exact per (41+k) (by omega)
  have inv : ∀ (w : List α) (k : ℕ),
      unaryP a n (((chain a n hn).eval w).val + k) ↔
      losing (family a n) (w ++ List.replicate k a) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro k
      simp [chain,unaryP]
    | append_singleton w x ih =>
      intro k
      rw [DFA.eval_append_singleton]
      by_cases hx : x = a
      · subst x
        simp only [chain,if_true,adv,List.append_assoc,List.singleton_append]
        simpa [chain,Nat.add_comm 1,List.replicate_succ] using ih (1+k)
      · rw [reset a x hx w hn]
        simp [chain,hx]
  ext w
  rw [DFA.mem_accepts]
  change (¬unaryP a n ((chain a n hn).eval w).val) ↔ ¬losing (family a n) w
  simpa using not_congr (inv w 0)

#print axioms sharpLower
#print axioms sharpUpper
end Subtraction
