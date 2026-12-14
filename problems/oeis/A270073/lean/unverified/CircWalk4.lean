import CircSize4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

noncomputable def walk (hp : p.Prime) : (k : ℕ) → (a : Label p) → Branch hp k a → ℍ[ℤ]
  | 0,a,_ => representative hp a
  | k+1,a,x => representative hp a * walk hp k x.1.val x.2

lemma walk_norm (hp : p.Prime) (k : ℕ) (a : Label p) (x : Branch hp k a) :
    normSq (walk hp k a x)=(p:ℤ)^(k+1) := by
  induction k generalizing a with
  | zero => simp [walk,rep_norm]
  | succ k ih => rw [walk,map_mul,rep_norm,ih,pow_succ' _ (k+1)]

lemma walk_clean (hp : p.Prime) (ht : p≠2) (k : ℕ) (a : Label p) (x : Branch hp k a) :
    modQ p (walk hp k a x)≠0 := by
  induction k generalizing a with
  | zero => exact nonzero hp.squarefree hp (rep_norm _ _)
  | succ k ih =>
    have hh := ih x.1.val x.2
    rw [walk]
    cases k with
    | zero =>
      rw [walk,← mul_one (representative hp x.1.val),next_clean hp ht]
      exact ⟨x.1.property,by rw [mul_one]; exact hh⟩
    | succ k =>
      rw [walk,next_clean hp ht]
      exact ⟨x.1.property,hh⟩


end FourSquareRefinement.Circle
