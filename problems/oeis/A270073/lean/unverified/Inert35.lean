import Factors367
namespace FourSquareRefinement.Aux35
open Blade
variable {N H n q : ℕ} {r s : ℤ}

lemma sevenRep (ho : N%2=1) (hr : IsSquare (-7:ZMod N)) :
    ∃ x y : ℤ, x^2+7*y^2=N := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hl,hd,h⟩ :=
    reducedOfRoot (by omega : 0<N) (by decide : (0:ℤ)<7) (by simpa using hr)
  have ha' : a ≤ 3 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have ht : (a=1 ∧ b=0 ∧ c=7) ∨ (a=2 ∧ b=1 ∧ c=4) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨u,v,by rw [h]; ring⟩
  have : (2:ℤ) ∣ N := ⟨u^2+u*v+2*v^2,by rw [h]; ring⟩
  omega

lemma small (hs : Squarefree N) (hr : ¬IsSquare (-7:ZMod N))
    (hu : (N:ZMod 7)≠0) (hh : IsSquare (N:ZMod 7)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ ¬IsSquare (q:ZMod 7) ∧ q^2 ≤ N := by
  obtain ⟨q,hp,hd,hq⟩ := primeObstruction hs (-7) (by simpa using hr)
  have ht : q ≠ 2 := by
    rintro rfl
    exact hq ⟨1,by decide⟩
  have hv : q ≠ 7 := by
    rintro rfl
    exact hq ⟨0,by decide⟩
  have : Fact q.Prime := ⟨hp⟩
  have hns : ¬IsSquare (q:ZMod 7) := mt (Seven.reciprocity ht hv).mpr (by simpa using hq)
  rcases le_or_gt (q^2) N with h|h
  · exact ⟨q,hp,hd,hns,h⟩
  obtain ⟨k,rfl⟩ := hd
  have hlt : k<q := by rw [sq] at h; exact lt_of_mul_lt_mul_left h (Nat.zero_le _)
  have hk := Nat.pos_of_ne_zero (right_ne_zero_of_mul hs.ne_zero)
  rw [Nat.cast_mul] at hu hh
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hns' : ¬ IsSquare (k:ZMod 7) := fun he =>
    hns (by simpa [right_ne_zero_of_mul hu] using hh.div he)
  obtain ⟨p,hp',hd',hn'⟩ := Seven.factor hns'
  have hl := Nat.le_of_dvd hk hd'
  exact ⟨p,hp',dvd_mul_of_dvd_right hd' _,hn',by rw [sq]; exact Nat.mul_le_mul (by omega) hl⟩

end FourSquareRefinement.Aux35
