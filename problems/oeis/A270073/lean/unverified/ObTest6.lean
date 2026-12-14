import OrExact6
namespace FourSquareRefinement.ExtraFilter
def oddFive (p : ℕ) : Bool := p%5==2 || p%5==3
def badFive (p : ℕ) := p≠2 ∧ p%5≠0 ∧ ((p%4==3) != oddFive p)=true
def badTen (p : ℕ) := p≠2 ∧ p%5≠0 ∧ ((p%8==5 || p%8==7) != oddFive p)=true

lemma five_iff (p : ℕ) : ¬IsSquare (p:ZMod 5) ↔ oddFive p=true := by
  rw [← ZMod.natCast_mod p 5]
  unfold oddFive
  have he : ∀ x : Fin 5, (¬ ∃ y : ZMod 5, (x.val:ZMod 5)=y*y) ↔
      (x.val==2 || x.val==3)=true := by decide
  exact he ⟨_,Nat.mod_lt p (by decide)⟩

lemma needed {p : ℕ} [Fact p.Prime] {s : ℤ} (hp : p≠2)
    (h : ¬IsSquare (((s*5:ℤ):ZMod p))) :
    (¬IsSquare (s:ZMod p) ↔ IsSquare (p:ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he := (legendreSym.eq_neg_one_iff p (a:=s*5)).mpr h
  have hr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=p) (by decide) hp
  rw [legendreSym.mul] at he
  rw [← legendreSym.eq_neg_one_iff,hr,← not_iff_not, ← legendreSym.eq_neg_one_iff']
  have hn : (s:ZMod p)≠0 := by
    intro hz
    rw [(legendreSym.eq_zero_iff p _).mpr hz] at he
    simp at he
  norm_num
  rcases legendreSym.eq_one_or_neg_one p hn with e|e <;> rw [e] at he ⊢ <;> simp_all
end FourSquareRefinement.ExtraFilter
