import CircWalk4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma walk_first (hp : p.Prime) (k : ℕ) (a : Label p) (x : Branch hp k a) :
    ∃ u : ℍ[ℤ], walk hp k a x=representative hp a*u := by
  cases k with
  | zero => exact ⟨1,(mul_one _).symm⟩
  | succ k => rw [walk]; exact ⟨_,rfl⟩

theorem walk_cover (hp : p.Prime) (ht : p≠2) (k : ℕ) (hw : normSq w=(p:ℤ)^(k+1))
    (hz : modQ p w≠0) :
    ∃ (a : Label p) (x : Branch hp k a) (e : ℍ[ℤ]), normSq e=1 ∧ w=walk hp k a x*e := by
  induction k generalizing w with
  | zero =>
    obtain ⟨a,b,hb,rfl⟩ := remove (w:=w) (m:=1) hp (by simpa using hw)
    exact ⟨line hp a,(),b,by simpa using hb,rfl⟩
  | succ k ih =>
    obtain ⟨a,b,hb,rfl⟩ := remove (w:=w) (m:=p^(k+1)) hp
      (by rw [hw,pow_succ' _ (k+1),Nat.cast_mul,Nat.cast_pow])
    have h : modQ p b≠0 := by
      intro he
      exact hz (by rw [mod_mul,he,mul_zero])
    rw [Nat.cast_pow] at hb
    obtain ⟨c,x,e,he,rfl⟩ := ih hb h
    have hne : c≠back hp (line hp a) := by
      obtain ⟨v,hv⟩ := walk_first hp k c x
      rw [hv,mul_assoc (representative hp c)] at hz
      exact ((next_clean hp ht _ _).mp hz).1
    exact ⟨line hp a,⟨⟨c,hne⟩,x⟩,e,he,by rw [← mul_assoc]; rfl⟩


end FourSquareRefinement.Circle
