import Composite6
namespace FourSquareRefinement.Primary

def plus (n : ℕ) := n%3=1 ∨ n%9=6
def minus (n : ℕ) := n%3=2 ∨ n%9=6

variable {n : ℕ} {a b : ℤ}

lemma nine (hs : Squarefree n) : ¬9 ∣ n := by
  intro h
  have he := Nat.isUnit_iff.mp (hs 3 h)
  omega

lemma plusResidue (hs : Squarefree n) (he : (n:ℤ)=a^2+6*b^2) : plus n := by
  have h := congrArg (fun z : ℤ => (z:ZMod 9)) he
  push_cast at h
  have ht : ∀ i j : ZMod 9, (i^2+6*j^2).val%3=1 ∨ (i^2+6*j^2).val=6 ∨
      (i^2+6*j^2).val=0 := by decide +kernel
  specialize ht a b
  rw [← h,ZMod.val_natCast] at ht
  have := nine hs
  unfold plus
  omega

lemma minusResidue (hs : Squarefree n) (he : (n:ℤ)=6*b^2-a^2) : minus n := by
  have h := congrArg (fun z : ℤ => (z:ZMod 9)) he
  push_cast at h
  have ht : ∀ i j : ZMod 9, (6*j^2-i^2).val%3=2 ∨ (6*j^2-i^2).val=6 ∨
      (6*j^2-i^2).val=0 := by decide +kernel
  specialize ht a b
  rw [← h,ZMod.val_natCast] at ht
  have := nine hs
  unfold minus
  omega

lemma notPlus (he : (n:ℤ)=2*a^2+3*b^2) : ¬plus n ∧ n%8≠7 := by
  have h := congrArg (fun z : ℤ => (z:ZMod 9)) he
  have h' := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at h h'
  have ht : ∀ i j : ZMod 9, (2*i^2+3*j^2).val%3≠1 ∧ (2*i^2+3*j^2).val≠6 := by decide +kernel
  have hu : ∀ i j : ZMod 8, (2*i^2+3*j^2).val≠7 := by decide +kernel
  specialize ht a b
  specialize hu a b
  rw [← h,ZMod.val_natCast] at ht
  rw [← h',ZMod.val_natCast] at hu
  unfold plus
  omega

lemma notMinus (he : (n:ℤ)=a^2-6*b^2) : ¬minus n ∧ n%8≠7 := by
  have h := congrArg (fun z : ℤ => (z:ZMod 9)) he
  have h' := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at h h'
  have ht : ∀ i j : ZMod 9, (i^2-6*j^2).val%3≠2 ∧ (i^2-6*j^2).val≠6 := by decide +kernel
  have hu : ∀ i j : ZMod 8, (i^2-6*j^2).val≠7 := by decide +kernel
  specialize ht a b
  specialize hu a b
  rw [← h,ZMod.val_natCast] at ht
  rw [← h',ZMod.val_natCast] at hu
  unfold minus
  omega

end FourSquareRefinement.Primary
