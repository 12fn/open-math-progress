import CircTrace4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

variable {l : List ℕ}

def clean (l : List ℕ) (q : ℍ[ℤ]) := ∀ d ∈ l, modQ d q≠0

lemma clean_of_mul (q r : ℍ[ℤ]) (h : clean l (q*r)) : clean l q ∧ clean l r := by
  constructor
  · intro d hd he
    apply h d hd
    rw [mod_mul,he,zero_mul]
  intro d hd he
  apply h d hd
  rw [mod_mul,he,mul_zero]

theorem unique_cut (h : primes l) (ho : 2 ∉ l)
    {x y : Family l} (hc : clean l (evalQ l h x*w))
    (he : evalQ l h x*w=evalQ l h y*t) : x=y ∧ w=t := by
  induction l with
  | nil =>
    have : Subsingleton (Family []) := inferInstanceAs (Subsingleton Unit)
    exact ⟨Subsingleton.elim _ _,by simpa [evalQ] using he⟩
  | cons p l ih =>
    obtain ⟨x,u⟩ := x
    obtain ⟨y,v⟩ := y
    simp only [evalQ,mul_assoc] at hc he
    have hx : line (first h) x=line (first h) y :=
      unique_odd (first h) (fun e => ho (by simp [e])) (hc p (by simp))
        (mark_factor _ _ _) (by rw [he]; exact mark_factor _ _ _)
    have hh := (line (first h)).injective hx
    subst y
    have hu := left_cancel (a:=representative (first h) (line (first h) x))
      (by rw [rep_norm]; exact_mod_cast (first h).ne_zero) he
    have hc' := (clean_of_mul _ _ hc).2
    obtain ⟨rfl,rfl⟩ := ih (rest h) (fun e => ho (by simp [e]))
      (fun d hd => hc' d (by simp [hd])) hu
    exact ⟨rfl,rfl⟩


end FourSquareRefinement.Circle
