import Basic

namespace OMA.S_oeis_a197988

def walks (M : MapData) : ℕ → Fin M.size → Fin M.size → ℕ
  | 0, d, e => if d=e then 1 else 0
  | n+1, d, e => walks M n (M.turn (M.flip d)) e +
      walks M n (M.turn.symm (M.flip d)) e

def walkTrace (n : ℕ) (M : MapData) : ℕ := ∑ d, walks M n d d

lemma equiv_commutes_inverse {α β : Type*} (h : α ≃ β) (r : Equiv.Perm α)
    (s : Equiv.Perm β) (hc : ∀ d, h (r d) = s (h d)) :
    ∀ d, h (r.symm d) = s.symm (h d) := by
  intro d
  apply s.injective
  simpa using (hc (r.symm d)).symm

lemma walks_transport (M N : MapData) (h : Fin M.size ≃ Fin N.size)
    (hf : ∀ d, h (M.flip d) = N.flip (h d))
    (ht : (∀ d, h (M.turn d) = N.turn (h d)) ∨
      (∀ d, h (M.turn d) = N.turn.symm (h d))) :
    ∀ n d e, walks M n d e = walks N n (h d) (h e) := by
  intro n
  induction n with
  | zero => intro d e; simp [walks]
  | succ n ih =>
    intro d e
    simp only [walks, ih]
    rcases ht with ht | ht
    · have hi := equiv_commutes_inverse h M.turn N.turn ht
      rw [ht, hi, hf]
    · have hi := equiv_commutes_inverse h M.turn N.turn.symm ht
      rw [ht, hi, hf]
      exact Nat.add_comm _ _

lemma isomorphic_walkTrace (n : ℕ) {M N : MapData} (hMN : Isomorphic M N) :
    walkTrace n M = walkTrace n N := by
  obtain ⟨h,hf,ht⟩ := hMN
  have hc : (∀ d, h (M.turn d) = N.turn (h d)) ∨
      (∀ d, h (M.turn d) = N.turn.symm (h d)) := by
    rcases ht with ⟨ht,_⟩ | ⟨ht,_⟩
    · exact Or.inl ht
    · exact Or.inr ht
  exact Fintype.sum_equiv h _ _ (fun d => walks_transport M N h hf hc n d d)

def classTrace (word : List ℕ) (n : ℕ) : Classes word → ℕ :=
  Quot.lift (fun P => walkTrace n P.val) (fun _ _ h => isomorphic_walkTrace n h)

lemma classTrace_mk (word : List ℕ) (n : ℕ) (M : MapData) (h : IsPatch word M) :
    classTrace word n (Quot.mk _ ⟨M,h⟩) = walkTrace n M := rfl

end OMA.S_oeis_a197988
