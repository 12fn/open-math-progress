import Geometry
namespace Fullerene

theorem allIntro {n : Nat} {test : Nat → Bool}
    (h : ∀ x, x < n → test x = true) : allBelow test n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact Bool.and_eq_true_iff.mpr ⟨h _ (by omega), ih (fun x hx => h _ (by omega))⟩

def chunk (g h : Graph) (start len : Nat) : Bool :=
  allBelow (fun x => g.out (start+x) == h.out (start+x)) len

theorem join {g h : Graph} {a b c : Nat}
    (first : chunk g h a b = true) (second : chunk g h (a+b) c = true) :
    chunk g h a (b+c) = true := by
  apply allIntro
  intro x hx
  by_cases e : x < b
  · exact below first x e
  · have v := below second (x-b) (by omega)
    rw [show a+x = a+b+(x-b) by omega]
    exact v

theorem assemble {g h : Graph} {n : Nat}
    (hg : g.order = n) (hh : h.order = n) (c : chunk g h 0 n = true) :
    same g h = true := by
  unfold same
  rw [hg,hh]
  refine Bool.and_eq_true_iff.mpr ⟨by simp, allIntro ?_⟩
  intro x hx
  have v := below c x hx
  simpa using v
end Fullerene
