import WeightMain4
namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

noncomputable def chi (n : ℕ) : ℝ := (ZMod.χ₄ n:ℤ)
noncomputable def phase (n : ℕ) : ℝ := chi (n+1)+chi (n+2)

lemma chi_abs (n : ℕ) : |chi n|≤1 := by
  have h : ∀ x : ZMod 4, |ZMod.χ₄ x|≤1 := by decide
  unfold chi
  exact_mod_cast h n

lemma chi_mul (i j : ℕ) : chi (i*j)=chi i*chi j := by
  unfold chi
  rw [Nat.cast_mul,map_mul,Int.cast_mul]

lemma phase_abs (n : ℕ) : |phase n|=1 := by
  have h : ∀ x : ZMod 4, |ZMod.χ₄ (x+1)+ZMod.χ₄ (x+2)|=1 := by decide
  unfold phase chi
  rw [← Int.cast_add,← Int.cast_abs,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,h]
  simp

lemma phase_step (n : ℕ) :
    (phase n=phase (n+1) ∧ chi (n+1)=0) ∨
    (phase n= -phase (n+1) ∧ chi (n+1)=phase n) := by
  have h : ∀ x : ZMod 4, let s := ZMod.χ₄ (x+1)+ZMod.χ₄ (x+2)
                          let t := ZMod.χ₄ (x+1+1)+ZMod.χ₄ (x+1+2)
                          (s=t ∧ ZMod.χ₄ (x+1)=0) ∨ (s= -t ∧ ZMod.χ₄ (x+1)=s) := by decide
  unfold phase chi
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  exact_mod_cast h n

lemma phase_sq (n : ℕ) : phase n^2=1 := by
  rw [← sq_abs,phase_abs,one_pow]


end FourSquareRefinement.Weight
