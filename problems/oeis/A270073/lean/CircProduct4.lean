import CircFactor4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

def product : List ℕ → ℍ[ℤ] → Prop
  | [],w => w=1
  | p::l,w => ∃ (a : Node p) (b : ℍ[ℤ]), product l b ∧ w=imageQ a*b

variable {l : List ℕ}

lemma product_norm (hl : ∀ p ∈ l, Nat.Prime p) (h : product l w) :
    normSq w=l.prod := by
  induction l generalizing w with
  | nil =>
    rw [product] at h
    simp [h]
  | cons p l ih =>
    rw [product] at h
    obtain ⟨a,b,hb,rfl⟩ := h
    rw [map_mul,image_norm (hl p (by simp)),ih (fun q hq => hl q (by simp [hq])) hb,
      List.prod_cons,Nat.cast_mul]

theorem decomposition (hl : ∀ p ∈ l, Nat.Prime p) (hf : Squarefree l.prod)
    (hw : normSq w=l.prod) :
    ∃ b e : ℍ[ℤ], product l b ∧ normSq e=1 ∧ w=b*e := by
  induction l generalizing w with
  | nil => exact ⟨1,w,rfl,by simpa using hw,(one_mul _).symm⟩
  | cons p l ih =>
    rw [List.prod_cons] at hf hw
    obtain ⟨a,b,hb,rfl⟩ := factor hf (hl p (by simp)) hw
    obtain ⟨u,e,hu,he,hue⟩ := ih (fun q hq => hl q (by simp [hq])) hf.of_mul_right hb
    refine ⟨imageQ a*u,e,?_,he,by rw [hue,mul_assoc]⟩
    rw [product]
    exact ⟨a,u,hu,rfl⟩

def wins (l : List ℕ) := ∃ b : ℍ[ℤ], product l b ∧ hit b

theorem products_iff (hl : ∀ p ∈ l, Nat.Prime p) (hf : Squarefree l.prod) :
    Good l.prod ↔ wins l := by
  constructor
  · intro h
    obtain ⟨w,hw,ht⟩ := from_good h
    obtain ⟨b,e,hb,he,rfl⟩ := decomposition hl hf hw
    exact ⟨b,hb,(hit_unit he b).mp (accepts_hit ht)⟩
  rintro ⟨b,hb,ht⟩
  exact hit_good (product_norm hl hb) ht

theorem criterion (hf : Squarefree n) : Good n ↔ wins n.primeFactorsList := by
  have h := Nat.prod_primeFactorsList hf.ne_zero
  simpa only [h] using products_iff (l:=n.primeFactorsList) (fun _ => Nat.prime_of_mem_primeFactorsList)
    (by rwa [h])


end FourSquareRefinement.Circle
