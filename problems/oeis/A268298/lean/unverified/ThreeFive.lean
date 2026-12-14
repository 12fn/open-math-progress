import Eight
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 4000 in
lemma three_five_base {d : ℕ} (hd : 0 < d) :
    3*(25*d).choose (3*d-1) < (15*d).choose (5*d-1) := by
  by_cases h : 40 ≤ d
  · exact weighted_pair (l:=14012) (u:=9635) h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  have hh : ∀ z : Fin 40, 0 < z.val →
      3*shortC (25*z.val) (3*z.val-1) < shortC (15*z.val) (5*z.val-1) := by decide +kernel
  rw [choose_short,choose_short]
  exact hh ⟨d,by omega⟩ hd
#print axioms three_five_base

lemma ratio_persist {A B C D x y z : ℕ} (hx : 0 < x) (_hz : 0 < z)
    (hy : 0 < y) (h1 : y^5*C ≤ x^5*A) (h2 : x^3*B ≤ z^3*D)
    (h3 : z*x ≤ y^2) (h4 : y ≤ x) (h : 3*A < B) : 3*C < D := by
  have h5 : x^2*z^3 ≤ y^5 := by
    apply (Nat.mul_le_mul_left_iff hx).mp
    calc
      _ = (z*x)^3 := by ring
      _ ≤ (y^2)^3 := Nat.pow_le_pow_left h3 _
      _ = y*y^5 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h4
  apply (Nat.mul_lt_mul_left (by positivity : 0 < y^5)).mp
  apply (Nat.mul_lt_mul_left (by positivity : 0 < x^3)).mp
  calc
    _ = x^3*(3*(y^5*C)) := by ring
    _ ≤ x^3*(3*(x^5*A)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    _ = x^5*(x^3*(3*A)) := by ring
    _ < x^5*(x^3*B) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h (by positivity)) (by positivity)
    _ ≤ x^5*(z^3*D) := Nat.mul_le_mul_left _ h2
    _ = x^3*(x^2*z^3*D) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h5)

lemma three_five_ratio {d R : ℕ} (hd : 0 < d) (hR : 5*d ≤ R) :
    3*(5*R).choose (3*d-1) < (3*R).choose (5*d-1) := by
  induction R,hR using Nat.le_induction with
  | base =>
    rw [← mul_assoc,← mul_assoc 3 5 d]
    exact three_five_base hd
  | succ R hR ih =>
    rw [Nat.mul_succ 5 R,Nat.mul_succ 3 R]
    let x := 5*R
    let y := x-(3*d-1)
    let z := x-2*(3*d-1)
    have he : y+(3*d-1)=5*R := by dsimp [y,x];omega
    have he' : z+2*(3*d-1)=5*R := by dsimp [z,x];omega
    refine ratio_persist (x:=5*R) (y:=y) (z:=z) (by omega) (by omega) (by omega)
      (binom_iter_hi (by omega) 5 ?_) (binom_iter_lo (by omega) 3 ?_) ?_ (by omega) ih
    · intro i hi
      have h1 : 5*R+i+1-(3*d-1)=y+(i+1) := by omega
      rw [h1];nlinarith
    · intro i hi
      have h1 : 3*R+i+1-(5*d-1)+(5*d-1) = 3*R+i+1 := by omega
      have h2 : 2*(3*d-1)*(3*R+i+1) ≤ 5*R*(5*d-1) := by
        have h3 : 3*d-1+1=3*d := by omega
        have h4 : 5*d-1+1=5*d := by omega
        nlinarith [Nat.mul_le_mul_left (2*(3*d-1)) (by omega : 3*R+i+1 ≤ 3*R+3),
          congrArg (fun z => z*(3*R+3)) h3,congrArg (fun z => z*R) h4]
      nlinarith [congrArg (fun z => z*(5*R)) h1,congrArg (fun z => z*(3*R+i+1)) he']
    · nlinarith
#print axioms three_five_ratio
