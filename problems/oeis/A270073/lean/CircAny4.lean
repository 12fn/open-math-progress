import CircTwo4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma remove (hp : p.Prime) (hw : normSq w=(p*m:ℕ)) :
    ∃ (a : Option (ZMod p)) (b : ℍ[ℤ]), normSq b=m ∧ w=representative hp (line hp a)*b := by
  obtain ⟨a,ha⟩ := some_mark (w:=w) hp (by rw [hw,Nat.cast_mul]; exact dvd_mul_right _ _)
  obtain ⟨b,hb⟩ := factor_mark hp ha
  rw [hb,map_mul,rep_norm,Nat.cast_mul] at hw
  exact ⟨(line hp).symm a,b,
    mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero) hw,
    by rw [Equiv.apply_symm_apply,hb]⟩

variable {l : List ℕ}

theorem cut (h : primes l) (hw : normSq w=(l.prod*m:ℕ)) :
    ∃ (x : Family l) (b : ℍ[ℤ]), normSq b=m ∧ w=evalQ l h x*b := by
  induction l generalizing w with
  | nil => exact ⟨(),w,by simpa using hw,by simp [evalQ]⟩
  | cons p l ih =>
    rw [List.prod_cons,mul_assoc] at hw
    obtain ⟨a,b,hb,rfl⟩ := remove (first h) hw
    obtain ⟨x,c,hc,rfl⟩ := ih (rest h) hb
    exact ⟨(a,x),c,hc,by rw [← mul_assoc]; rfl⟩


end FourSquareRefinement.Circle
