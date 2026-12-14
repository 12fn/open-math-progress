import Five35
namespace FourSquareRefinement.Aux35
variable {n H q : ℕ} {r s : ℤ}

lemma smallInert (ho : H%2=1) (hh : (H:ℤ)=aux r s) (hr : (r:ZMod 7)≠0)
    (hf : ¬∃ x y : ℤ, x^2+7*y^2=H) :
    ∃ q : ℕ, q.Prime ∧ q ∣ H ∧ ¬IsSquare (q:ZMod 7) ∧ q^2 ≤ H ∧
      ¬ Even (padicValNat q H) := by
  obtain ⟨N,g,rfl,hs⟩ := Nat.sq_mul_squarefree H
  have hg : g≠0 := by intro h; subst g; simp at ho
  have hN : N%2=1 := by
    by_contra hu
    have ht := dvd_mul_of_dvd_right (show 2 ∣ N by omega) (g^2)
    omega
  have hn : ¬IsSquare (-7:ZMod N) := by
    intro h
    obtain ⟨x,y,he⟩ := sevenRep hN h
    exact hf ⟨g*x,g*y,by push_cast; linear_combination (g:ℤ)^2*he⟩
  have he := congrArg (fun z : ℤ => (z:ZMod 7)) hh
  unfold aux at he
  push_cast at he
  rw [show (7:ZMod 7)=0 by decide,zero_mul,zero_add] at he
  have hu : (N:ZMod 7)≠0 ∧ IsSquare (N:ZMod 7) := by
    exact (show ∀ a b c : ZMod 7, a≠0 → b^2*c=a^2-20*a^2 → c≠0 ∧ IsSquare c by
      decide +kernel) _ _ _ hr he
  obtain ⟨q,hq,hd,hi,hl⟩ := small hs hn hu.1 hu.2
  exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hi,hl.trans (Nat.le_mul_of_pos_left N (by positivity)),
    Core.valuation hs hg hq hd⟩

lemma residues {q : ℕ} (hp : q.Prime) (h : (q:ZMod 5)=1 ∨ (q:ZMod 5)=4)
    (h7 : ¬IsSquare (q:ZMod 7)) : 19 ≤ q ∧ (q%5=1 ∨ q%5=4) ∧
    (q%7=3 ∨ q%7=5 ∨ q%7=6) := by
  have h5' : q%5=1 ∨ q%5=4 := by
    have ht : ∀ a : ZMod 5, (a=1 ∨ a=4) → a.val=1 ∨ a.val=4 := by decide
    simpa only [ZMod.val_natCast] using ht _ h
  have h7' : q%7=3 ∨ q%7=5 ∨ q%7=6 := by
    have ht : ∀ a : ZMod 7, ¬IsSquare a → a.val=3 ∨ a.val=5 ∨ a.val=6 := by decide
    simpa only [ZMod.val_natCast] using ht _ h7
  refine ⟨?_,h5',h7'⟩
  have := hp.two_le
  by_contra! hl
  interval_cases q <;> norm_num at hp <;> omega

end FourSquareRefinement.Aux35
