import OrientationFinite
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem reversing_automorphism_involutive {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n) (h : Equiv.Perm (Fin M.size))
    (hf : ∀ d, h (M.flip d)=M.flip (h d))
    (ht : ∀ d, h (M.turn d)=M.turn.symm (h d))
    (hr : (face M).SameCycle (M.flip (h M.root)) M.root) : Function.Involutive h := by
  have hff (d : Fin M.size) := (hM.1 d).1
  have h2f (d : Fin M.size) : (h.trans h) (M.flip d)=M.flip ((h.trans h) d) := by
    change h (h (M.flip d))=M.flip (h (h d))
    rw [hf,hf]
  have h2t (d : Fin M.size) : (h.trans h) (M.turn d)=M.turn ((h.trans h) d) := by
    change h (h (M.turn d))=M.turn (h (h d))
    rw [ht,commuting_inverse M.turn M.turn.symm h ht]
    rfl
  have h2r : (face M).SameCycle ((h.trans h) M.root) M.root := by
    have hh := face_cycle_reversing h hff hf ht hr
    rw [hf,hff] at hh
    exact hh.trans hr
  have heq := oriented_automorphism_trivial hM hn (h.trans h) h2f h2t h2r
  intro d
  exact congrArg (fun q : Equiv.Perm (Fin M.size) => q d) heq

theorem reversing_automorphism_unique {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n) (h g : Equiv.Perm (Fin M.size))
    (hf : ∀ d, h (M.flip d)=M.flip (h d))
    (ht : ∀ d, h (M.turn d)=M.turn.symm (h d))
    (hr : (face M).SameCycle (M.flip (h M.root)) M.root)
    (gf : ∀ d, g (M.flip d)=M.flip (g d))
    (gt : ∀ d, g (M.turn d)=M.turn.symm (g d))
    (gr : (face M).SameCycle (M.flip (g M.root)) M.root) : h=g := by
  have hff (d : Fin M.size) := (hM.1 d).1
  have h2f (d : Fin M.size) : (h.trans g) (M.flip d)=M.flip ((h.trans g) d) := by
    change g (h (M.flip d))=M.flip (g (h d))
    rw [hf,gf]
  have h2t (d : Fin M.size) : (h.trans g) (M.turn d)=M.turn ((h.trans g) d) := by
    change g (h (M.turn d))=M.turn (g (h d))
    rw [ht,commuting_inverse M.turn M.turn.symm g gt]
    rfl
  have h2r : (face M).SameCycle ((h.trans g) M.root) M.root := by
    have hh := face_cycle_reversing g hff gf gt hr
    rw [gf,hff] at hh
    exact hh.trans gr
  have heq := oriented_automorphism_trivial hM hn (h.trans g) h2f h2t h2r
  have hg := reversing_automorphism_involutive hM hn g gf gt gr
  apply Equiv.ext
  intro d
  apply g.injective
  exact (congrArg (fun q : Equiv.Perm (Fin M.size) => q d) heq).trans (hg d).symm

end OMA.A198014Work
