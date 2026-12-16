import CircBack4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

theorem back_iff (hp : p.Prime) (ht : p≠2) (a b : Label p)
    (hw : modQ p (representative hp b*w)≠0) :
    modQ p (representative hp a*(representative hp b*w))=0 ↔ b=back hp a := by
  constructor
  · intro he
    have : Fact p.Prime := ⟨hp⟩
    have hz : star (modQ p (representative hp b*w))*modQ p (star (representative hp a))=0 := by
      rw [mod_star,← star_mul,← mod_mul,he,star_zero]
    have hm : marked (star (representative hp a)) b :=
      sandwich (two_ne hp ht) hw hz (mark_factor hp b w)
    exact (conjugate_label hp a).unique hm (back_mark hp a)
  rintro rfl
  rw [← mul_assoc,mod_mul,back_zero,zero_mul]

theorem next_clean (hp : p.Prime) (ht : p≠2) (a b : Label p) :
    modQ p (representative hp a*(representative hp b*w))≠0 ↔
      b≠back hp a ∧ modQ p (representative hp b*w)≠0 := by
  by_cases he : modQ p (representative hp b*w)=0
  · simp [mod_mul p (representative hp a),he]
  simp [Ne,back_iff hp ht a b he,he]


end FourSquareRefinement.Circle
