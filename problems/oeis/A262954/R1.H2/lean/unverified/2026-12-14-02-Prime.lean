import Rec
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

noncomputable def eps (p : ℕ) : ℤ := delta p / 2

theorem delta_one : delta 1 = 1 := by
  have h := oriented_full 0
  norm_num [sigma, chi, valid] at h
  norm_num [delta,sigma,chi,valid,h]

open scoped Classical in
theorem prime_sign (hp : p.Prime) (h8 : p%8=1)
    (he : a^2+↑(1:ℕ)*b^2 = (p:ℤ)) (ha : ¬(p:ℤ) ∣ a) :
    eps p = if bright (a,b) then 1 else -1 := by
  have h := delta_act hp h8 (m:=1) rfl he ha
  rw [mul_one, if_neg hp.not_dvd_one,delta_one] at h
  unfold eps
  split_ifs at * <;> omega

theorem eps_sq (hp : p.Prime) (h8 : p%8=1) : eps p ^ 2 = 1 := by
  obtain ⟨a,b,he,ha⟩ := split_sign (.inl rfl) hp (by omega) (by simp [valid,h8])
  rw [prime_sign hp h8 he ha]
  split <;> norm_num

theorem one_rec (hp : p.Prime) (h8 : p%8=1) (hm : m%8=1) :
    delta (p*m) + (if p ∣ m then delta (m/p) else 0) = 2*eps p*delta m := by
  obtain ⟨a,b,he,ha⟩ := split_sign (.inl rfl) hp (by omega) (by simp [valid,h8])
  rw [prime_sign hp h8 he ha]
  exact delta_act hp h8 hm he ha

theorem inert_lights (hp : p.Prime) (hp' : p%8=3 ∨ p%8=7) (m : ℕ) :
    (lights (p*m)).ncard = if p ∣ m then (lights (m/p)).ncard else 0 := by
  have hh := inert_sign (.inl rfl) hp (by omega) (by simp [valid]; omega)
  rw [← light_common hp (by omega)]
  congr 1
  ext z
  refine ⟨fun hz => ⟨⟨hz.1,?_⟩,hz.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have hv : p ∣ z.1.natAbs^2 + 1*z.2.natAbs^2 := by
    rw [quad_nat hz.1]
    exact dvd_mul_right .. 
  obtain ⟨ha,hb⟩ := inert_dvd hp hh hv
  exact ⟨Int.natCast_dvd.mpr ha,Int.natCast_dvd.mpr hb⟩

def usign (p : ℕ) : ℤ := if p%8=5 then -1 else 1

theorem other_rec (hp : p.Prime) (h8 : p%8≠1) (hm : (p*m)%8=1) :
    delta (p*m) = if p ∣ m then usign p * delta (m/p) else 0 := by
  have ho : (p*m)%2=1 := by omega
  have hp' : p%2=1 := odd_dvd ho (dvd_mul_right ..)
  have hm' : m%2=1 := odd_dvd ho (dvd_mul_left ..)
  have h := sigma_rec hp hp' hm' 1
  unfold delta usign
  by_cases h5 : p%8=5
  · have hm5 : m%8=5 := by rw [Nat.mul_mod,h5] at hm; omega
    have h₁ := oriented_rec hp h5 hm5
    simp [chi,valid,h5] at h ⊢
    split_ifs at * <;> omega
  · have h₁ := inert_lights hp (by omega) m
    rw [lights_size ho] at h₁
    simp [chi,valid,h5,h8] at h ⊢
    by_cases hd : p ∣ m
    · rw [if_pos hd, lights_size (odd_dvd hm' (Nat.div_dvd_of_dvd hd))] at h₁
      simp only [if_pos hd] at h ⊢
      omega
    · simp only [if_neg hd] at h h₁ ⊢
      omega

end A262954.Twist
