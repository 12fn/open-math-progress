import CircCount4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

def Family : List ℕ → Type
  | [] => Unit
  | p::l => Option (ZMod p) × Family l

def primes (l : List ℕ) := ∀ p ∈ l, Nat.Prime p
variable {l : List ℕ}

lemma first (h : primes (p::l)) : p.Prime := h p (by simp)
lemma rest (h : primes (p::l)) : primes l := fun q hq => h q (by simp [hq])

lemma family_finite (h : primes l) : Finite (Family l) := by
  induction l with
  | nil => change Finite Unit; infer_instance
  | cons p l ih =>
    have : NeZero p := ⟨(first h).ne_zero⟩
    have := ih (rest h)
    change Finite (Option (ZMod p) × Family l)
    infer_instance

lemma family_card (h : primes l) : Nat.card (Family l)=(l.map (·+1)).prod := by
  induction l with
  | nil => simp [Family]
  | cons p l ih =>
    have : NeZero p := ⟨(first h).ne_zero⟩
    change Nat.card (Option (ZMod p) × Family l)=_
    rw [Nat.card_prod,ih (rest h),Nat.card_eq_fintype_card,Fintype.card_option,ZMod.card]
    rfl

noncomputable def evalQ : (l : List ℕ) → primes l → Family l → ℍ[ℤ]
  | [],_,_ => 1
  | p::l,h,x => representative (first h) (line (first h) x.1) * evalQ l (rest h) x.2

lemma eval_norm (h : primes l) (x : Family l) : normSq (evalQ l h x)=l.prod := by
  induction l with
  | nil => simp [evalQ]
  | cons p l ih => rw [evalQ,map_mul,rep_norm,ih,List.prod_cons,Nat.cast_mul]

noncomputable def assemble (h : primes l) (x : Family l × Sphere 1) : Sphere l.prod :=
  ⟨evalQ l h x.1*x.2.val,by rw [map_mul,eval_norm,x.2.property,Nat.cast_one,mul_one]⟩


end FourSquareRefinement.Circle
