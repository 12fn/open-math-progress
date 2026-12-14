import CircFamily4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

variable {l : List ℕ}

theorem parametrizes (h : primes l) (hf : Squarefree l.prod) :
    Function.Bijective (assemble h) := by
  induction l with
  | nil =>
    have hh : assemble h=(Equiv.uniqueProd (Sphere 1) Unit).toFun := by
      funext x
      apply Subtype.ext
      change 1*x.2.val=x.2.val
      rw [one_mul]
    rw [hh]; exact Equiv.bijective _
  | cons p l ih =>
    rw [List.prod_cons] at hf
    let e := Equiv.ofBijective _ (ih (rest h) hf.of_mul_right)
    let f := ((Equiv.prodAssoc (Option (ZMod p)) (Family l) (Sphere 1)).trans
      (Equiv.prodCongr (line (first h)) e)).trans (split (first h) hf)
    have hh : assemble h=f.toFun := by
      funext x
      apply Subtype.ext
      change evalQ (p::l) h x.1*x.2.val=representative (first h) (line (first h) x.1.1)*
        (evalQ l (rest h) x.1.2*x.2.val)
      rw [evalQ,mul_assoc]
    rw [hh]
    exact f.bijective

theorem family_iff (h : primes l) (hf : Squarefree l.prod) :
    Good l.prod ↔ ∃ x : Family l, hit (evalQ l h x) := by
  constructor
  · intro h₁
    obtain ⟨w,hw,ht⟩ := from_good h₁
    obtain ⟨⟨x,e⟩,he⟩ := (parametrizes h hf).2 ⟨w,hw⟩
    have hh : evalQ l h x*e.val=w := congrArg Subtype.val he
    exact ⟨x,(hit_unit (a:=e.val) (by simpa using e.property) _).mp (by rw [hh];exact accepts_hit ht)⟩
  rintro ⟨x,hx⟩
  exact hit_good (eval_norm h x) hx


end FourSquareRefinement.Circle
