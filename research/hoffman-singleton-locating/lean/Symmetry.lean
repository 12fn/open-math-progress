import Bounds

namespace Hoffman

-- The four rows of certificate/generators.txt
def generator (i : Fin 4) (v : V) : V :=
  match i.val with
  | 0 =>
    [34,17,43,3,4,46,1,26,21,22,
     9,8,7,35,37,25,10,47,19,15,
     42,24,30,12,13,5,36,6,38,39,
     31,16,20,33,49,11,45,40,48,0,
     32,27,14,2,29,23,18,41,28,44][v.val]'v.isLt
  | 1 =>
    [17,18,19,29,27,11,10,33,3,48,
     23,41,1,0,35,5,42,13,39,6,
     32,21,20,49,8,34,44,31,4,7,
     36,30,38,24,12,16,28,15,26,25,
     43,46,40,14,22,45,37,47,9,2][v.val]'v.isLt
  | 2 =>
    [9,33,31,19,29,35,0,25,28,23,
     2,32,21,44,42,39,6,43,17,36,
     11,12,49,46,48,37,30,20,18,24,
     45,10,13,47,14,5,3,34,38,4,
     8,22,7,40,27,41,16,1,15,26][v.val]'v.isLt
  | _ =>
    [0,4,44,42,40,31,33,9,37,20,
     36,38,12,27,17,46,48,15,32,14,
     26,28,23,47,6,1,3,41,2,43,
     30,29,18,24,19,45,39,21,13,22,
     35,49,7,16,8,25,34,10,5,11][v.val]'v.isLt

def Preserves (g : V → V) : Prop :=
  Function.Bijective g ∧ ∀ u v, H.Adj u v ↔ H.Adj (g u) (g v)

set_option maxHeartbeats 50000000 in
theorem generators_ok : ∀ i, Preserves (generator i) := by
  have hj : ∀ i, ∀ y, ∃ x, generator i x = y := by decide +kernel
  have ha : ∀ i u v, adjacent u v = adjacent (generator i u) (generator i v) := by
    decide +kernel
  intro i
  refine ⟨⟨(Finite.injective_iff_surjective).mpr (hj i), hj i⟩, ?_⟩
  intro u v
  change adjacent u v = true ↔ adjacent (generator i u) (generator i v) = true
  rw [ha i u v]

theorem closed {g h : V → V} (hg : Preserves g) (hh : Preserves h) :
    Preserves (g ∘ h) :=
  ⟨hg.1.comp hh.1, fun u v => (hh.2 u v).trans (hg.2 _ _)⟩

theorem relabel {g : V → V} (hg : Preserves g) {k : ℕ} (p : Fin k ≃ Fin k)
    {f : V → Fin k} (hf : NL f) : NL (fun u => p (f (g u))) := by
  have vis (u : V) (j : Fin k) :
      Sees (fun u => p (f (g u))) u (p j) ↔ Sees f (g u) j := by
    constructor
    · rintro ⟨w,h,e⟩
      exact ⟨g w, (hg.2 _ _).mp h, p.injective e⟩
    · rintro ⟨w,h,e⟩
      obtain ⟨x,rfl⟩ := hg.1.2 w
      exact ⟨x, (hg.2 _ _).mpr h, congrArg p e⟩
  refine ⟨p.surjective.comp (hf.1.comp hg.1.2), ?_, ?_⟩
  · intro u v h eq
    exact hf.2.1 _ _ ((hg.2 u v).mp h) (p.injective eq)
  · intro u v same he
    exact hg.1.1 (hf.2.2 _ _ (p.injective same)
      fun j => (vis u j).symm.trans ((he (p j)).trans (vis v j)))

#print axioms generators_ok
#print axioms closed
#print axioms relabel
end Hoffman
