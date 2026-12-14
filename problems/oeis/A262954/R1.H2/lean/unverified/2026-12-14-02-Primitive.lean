import Eight
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

variable {t q v : ℕ}

theorem eight_point (he : m=8*(8*t^2)+1) : ((1,8*t) : Pt) ∈ oriented m := by
  constructor
  · change (1:ℤ)^2+↑(1:ℕ)*(8*t)^2 = m
    rw [he]; push_cast; ring
  · exact dvd_mul_right ..

theorem oriented_pos (he : m=8*(8*t^2)+1) : 0 < (oriented m).ncard :=
  (Set.ncard_pos ((reps_fin (by decide : 0<1) m).subset fun _ hz => hz.1)).mpr
    ⟨_,eight_point he⟩

theorem scale_less (hq : q.Prime) (he : p*q^2=8*(8*t^2)+1) :
    (oriented p).ncard < (oriented (p*q^2)).ncard := by
  rw [← Set.ncard_image_of_injective _ (scale_inj hq.pos)]
  refine Set.ncard_lt_ncard ?_ ((reps_fin (by decide : 0<1) _).subset fun _ hz => hz.1)
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,dvd_mul_of_dvd_right hz.2 _⟩
    change ((q:ℤ)*z.1)^2 + ↑(1:ℕ)*((q:ℤ)*z.2)^2 = ↑(p*q^2)
    have hu : z.1^2 + ↑(1:ℕ)*z.2^2 = (p:ℤ) := hz.1
    push_cast at hu ⊢
    linear_combination (q:ℤ)^2*hu
  · intro h
    obtain ⟨z,_,hz⟩ := h (eight_point he)
    have hh : (q:ℤ)*z.1=1 := (Prod.mk.inj hz).1
    exact hq.not_dvd_one (Int.natCast_dvd.mp (show (q:ℤ) ∣ (1:ℤ) from ⟨_,hh.symm⟩))

theorem no_odd (hm : m%2=1) (hs : sigma 2 m=3) : ∃ v : ℕ, m=v^2 := by
  obtain ⟨p,j,k,hp,hv,hj,hd,rfl,he⟩ := peel_pos hm (show 1 < sigma 2 m by omega)
  rw [hs] at he
  have hh := Int.le_of_dvd (show (0:ℤ)<3 by decide) (show (j+1:ℤ) ∣ 3 from ⟨_,he⟩)
  have : j≤2 := by omega
  interval_cases j <;> norm_num at he
  · omega
  · obtain ⟨v,rfl,_⟩ := plain_of_one (odd_dvd hm (dvd_mul_left ..)) (show sigma 2 k=1 by omega)
    exact ⟨p*v,(mul_pow ..).symm⟩

theorem no_double (hp : p.Prime) (hp1 : p%8=1) (hq : q.Prime) (hq5 : q%8=5)
    (he : p*q^2=8*(8*t^2)+1) (hs : mass (p*q^2)=8)
    (h₂ : sigma 2 (p*q^2)=2) : False := by
  have hm : (p*q^2)%8=1 := by omega
  have hne : p ≠ q := by rintro rfl; omega
  have hd : ¬q ∣ p := by rw [Nat.prime_dvd_prime_iff_eq hq hp]; exact hne.symm
  have h₁ := sigma_powers hq (by omega) hd (show p%2=1 by omega) 1 2
  rw [mul_comm (q^2),sigma_at_prime hp hp1] at h₁
  norm_num [s,valid,hq5] at h₁
  have hδ := (delta_powers hq (by omega) hd 2 (by rwa [mul_comm])).1
  rw [mul_comm (q^2)] at hδ
  norm_num [d,hq5,pairWeight,usign] at hδ
  have h := scale_less hq he
  have hh := sigma_at_prime hp hp1 1
  rw [mass_eq hm] at hs
  unfold delta at hδ hs
  omega

end A262954.Twist
