import Structural

namespace OMA.S_oeis_a197988

lemma sameCycle_iff_label {k : ℕ} (f : Equiv.Perm (Fin k))
    (label : Fin k → ℕ) (representative : ℕ → Fin k) (steps : Fin k → ℕ)
    (hl : ∀ d, label (f d)=label d)
    (hp : ∀ d, (f^steps d) d=representative (label d)) (d e : Fin k) :
    f.SameCycle d e ↔ label d=label e := by
  have hs (a : Fin k) : f.SameCycle a (representative (label a)) := by
    refine ⟨(steps a:ℤ),?_⟩
    simpa using hp a
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => simpa [pow_succ',Equiv.Perm.mul_apply,hl] using ih
  · intro h
    have hd := hs d
    rw [h] at hd
    exact hd.trans (hs e).symm

end OMA.S_oeis_a197988
