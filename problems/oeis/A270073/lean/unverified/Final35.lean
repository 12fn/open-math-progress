import InertPair35
namespace FourSquareRefinement.Aux35
variable {n H : ℕ} {r s : ℤ}

def Blocked (H : ℕ) :=
  ∃ q : ℕ, q.Prime ∧ 19 ≤ q ∧ q ∣ H ∧ (q%5=1 ∨ q%5=4) ∧
    (q%7=3 ∨ q%7=5 ∨ q%7=6) ∧ q^2 ≤ H ∧ ¬ Even (padicValNat q H)

theorem obstruction (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2)
    (h5 : (n:ZMod 5)=1 ∨ (n:ZMod 5)=4) (h8 : n%8=7)
    (hh : (H:ℤ)=aux r s) (hr : (r:ZMod 7)≠0) (hqr : IsSquare (r:ZMod 7))
    (hu : 0<7*s+r) (hb : 0 ≤ r*(5*r-6*s) ∨ 29 ∣ H) (hf : ¬Good n) : Blocked H := by
  have ho : H%2=1 := by
    have h := congrArg (fun z : ℤ => (z:ZMod 8)) hn
    have h' := congrArg (fun z : ℤ => (z:ZMod 8)) hh
    unfold aux at h'
    push_cast at h h'
    rw [← ZMod.natCast_mod n 8,h8] at h
    have hh' : ∀ a b : ZMod 8, (↑(7:ℕ):ZMod 8)=6*b^2-a^2 →
        (7*b+a)^2-20*a^2=↑(5:ℕ) := by decide +kernel
    have hl := (ZMod.natCast_eq_natCast_iff _ _ 8).mp (h'.trans (hh' _ _ h))
    change H%8=5%8 at hl
    omega
  have hns : ¬∃ x y : ℤ, x^2+7*y^2=H := by
    intro h
    apply hf
    rcases hb with h1|h1
    · exact ofSeven hs hn hu h1 hqr ho hh h
    exact of29 hs hn hu hqr ho hh h h1
  obtain ⟨q,hq,hd,h7,hl,he⟩ := smallInert ho hh hr hns
  obtain ⟨h19,h5',h7'⟩ := residues hq (split5 hs hn h5 hh hq hd h7) h7
  exact ⟨q,hq,h19,hd,h5',h7',hl,he⟩

end FourSquareRefinement.Aux35
#print axioms FourSquareRefinement.Aux35.obstruction
