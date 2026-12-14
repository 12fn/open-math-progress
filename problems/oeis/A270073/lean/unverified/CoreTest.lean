import Inert2
namespace FourSquareRefinement.Core

variable {n H : ℕ} {r s : ℤ}

def Obstructed (H : ℕ) := ∃ q : ℕ, q.Prime ∧ q ∣ H ∧ (q%8=3 ∨ q%8=5) ∧
  q^2 ≤ H ∧ ¬Even (padicValNat q H)

lemma getFactor (hh : H%8=7) (ht : ¬Two H) : Obstructed H := by
  obtain ⟨n,g,rfl,hn⟩ := Nat.sq_mul_squarefree H
  have hg : g≠0 := by intro h; simp [h] at hh
  have hm : n%8=7 := by
    rw [sq,Nat.mul_mod,Nat.mul_mod g] at hh
    have ha : ∀ x y : Fin 8, ((x.val*x.val)%8*(y.val%8))%8=7 → y.val=7 := by decide
    apply ha ⟨g%8,by omega⟩ ⟨n%8,by omega⟩
    simpa only [Nat.mod_mod]
  obtain ⟨q,hq,hd,h,hb⟩ := leastInert hn hm (fun hr => ht ((coreTwo (by omega : g^2*n%2=1)).mpr
    ⟨n,g,rfl,hn,hr⟩))
  exact ⟨q,hq,dvd_mul_of_dvd_right hd _,h,hb.trans (Nat.le_mul_of_pos_left n (by positivity)),
    valuation hn hg hq hd⟩

lemma orientedEleven (hh : H%8=7) (he : (H:ℤ)=aux r s) (h : ¬Obstructed H) :
    ∃ M l : ℤ, M^2+11*l^2=4*aux r s ∧ (11:ℤ) ∣ M-2*(2*r+s) := by
  have ht : Two H := by by_contra hu; exact h (getFactor hh hu)
  obtain ⟨M,l,hm⟩ := (switch (U:=2*r+s) (s:=s) (by omega : H%2=1) he).mpr ht
  rw [he] at hm
  rcases orient hm with hu|hu
  · exact ⟨M,l,hm,hu⟩
  exact ⟨-M,l,by rwa [neg_sq],by omega⟩

theorem restriction (hn : (n:ℤ)=r^2+6*s^2) (hp : n%8=7) (he : (H:ℤ)=aux r s)
    (hf : ¬Good n) :
    Obstructed H ∨
      (∃ M l : ℤ, M^2+11*l^2=4*aux r s ∧ (11:ℤ) ∣ M-2*(2*r+s)) ∧
      ∀ M l : ℤ, M^2+11*l^2=4*aux r s → (11:ℤ) ∣ M-2*(2*r+s) →
        121*l^2 < (M+offset r s)^2 := by
  by_cases h : Obstructed H
  · exact .inl h
  exact .inr ⟨orientedEleven (auxSeven hn hp he) he h,
    fun _ _ hm hd => lt_of_not_ge fun hb => hf (ofEleven hn hm hd hb)⟩

end FourSquareRefinement.Core
#print axioms FourSquareRefinement.Core.restriction
