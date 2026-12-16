import ModThreeSorting
namespace ModThreeSpread

theorem balanced_squarefree_mod_three {n : ℕ} (hn : 5<n) (hsf : Squarefree n)
    (hmod : n%3=2) (hrep : ∃ x y z : ℕ, x^2+y^2+z^2=n) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ x^2+y^2+z^2=n ∧ 2*(x-z)^2 ≤ n := by
  apply balanced_nat hmod hrep
  intro y he
  have hy : IsUnit y := hsf y ⟨5,by rw [he]; ring⟩
  have hy1 : y=1 := Nat.isUnit_iff.mp hy
  rw [hy1] at he
  norm_num at he
  omega

end ModThreeSpread
