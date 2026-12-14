import CoreTest
namespace FourSquareRefinement.Primary

lemma absNorm {n : ℕ} (hn : 0<n) (hr : IsSquare (6:ZMod n)) :
    ∃ a b : ℤ, (Pell.Q a b).natAbs=n := by
  induction n using induction_on_primes with
  | zero => omega
  | one => exact ⟨1,0,by decide⟩
  | prime_mul p n hp ih =>
    have hn' := (Nat.pos_of_mul_pos_left hn)
    obtain ⟨x,y,h⟩ := ih hn' (by
      simpa only [map_ofNat] using hr.map (ZMod.castHom (dvd_mul_left n p) (ZMod n)))
    obtain ⟨u,v,he⟩ := Pell.ofRoot hp (by
      simpa only [map_ofNat] using hr.map (ZMod.castHom (dvd_mul_right p n) (ZMod p)))
    refine ⟨u*x+6*v*y,u*y+v*x,?_⟩
    rw [show Pell.Q (u*x+6*v*y) (u*y+v*x)=Pell.Q u v * Pell.Q x y by unfold Pell.Q; ring,
      Int.natAbs_mul,h,he]

lemma posChoice {n : ℕ} (hn : 0<n) (hr : IsSquare (-6:ZMod n)) :
    (∃ x y : ℤ, (n:ℤ)=x^2+6*y^2) ∨ (∃ x y : ℤ, (n:ℤ)=2*x^2+3*y^2) := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D:=6) hn (by decide) (by simpa)
  have ha' : a ≤ 2 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have cases : (a=1 ∧ b=0 ∧ c=6) ∨ (a=2 ∧ b=0 ∧ c=3) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .inl ⟨u,v,by rw [he]; ring⟩
  exact .inr ⟨u,v,by rw [he]; ring⟩

lemma negChoice {n : ℕ} (hn : 0<n) (hr : IsSquare (6:ZMod n)) :
    (∃ x y : ℤ, 0 ≤ x ∧ 0 < y ∧ x ≤ 2*y ∧ (n:ℤ)=6*y^2-x^2) ∨
    (∃ x y : ℤ, (n:ℤ)=x^2-6*y^2) := by
  obtain ⟨x,y,h⟩ := absNorm hn hr
  unfold Pell.Q at h
  rcases le_total 0 (x^2-6*y^2) with hl|hl
  · exact .inr ⟨x,y,by omega⟩
  exact .inl (Pell.bounded hn x y (by omega))

end FourSquareRefinement.Primary
