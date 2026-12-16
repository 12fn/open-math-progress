import RotorCorners4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

lemma bounds (hs : 0<s) (ht : normSq t=(n:ℤ)*s) :
    0≤nextS n s t ∧ nextS n s t≤ s := by
  have h₀ := rem_norm ht
  have h₁ := rem_bound hs t
  have h₂ := normSq_nonneg (a:=remQ s t)
  constructor
  · apply nonneg_of_mul_nonneg_right _ hs
    rwa [← h₀]
  apply le_of_mul_le_mul_left _ hs
  rwa [← h₀,← sq]

lemma strict (hs : 0<s) (ht : normSq t=(n:ℤ)*s) (hd : ¬s ∣ (n:ℤ)) :
    0<nextS n s t ∧ nextS n s t<s := by
  obtain ⟨h₁,h₂⟩ := bounds hs ht
  have h := mt (flat hs ht) hd
  omega

def reduce (n : ℕ) (s : ℤ) (t : ℍ[ℤ]) : ℤ × ℍ[ℤ] :=
  if h : (¬s ∣ (n:ℤ)) ∧ 0<nextS n s t ∧ nextS n s t<s then
    reduce n (nextS n s t) (nextT n s t)
  else (s,t)
termination_by s.toNat
decreasing_by omega

lemma stop (hd : s ∣ (n:ℤ)) (t : ℍ[ℤ]) : reduce n s t=(s,t) := by
  rw [reduce,dif_neg (fun h => h.1 hd)]

lemma step (hs : 0<s) (ht : normSq t=(n:ℤ)*s) (hd : ¬s ∣ (n:ℤ)) :
    reduce n s t=reduce n (nextS n s t) (nextT n s t) := by
  rw [reduce,dif_pos ⟨hd,strict hs ht hd⟩]


end FourSquareRefinement.Rotor
