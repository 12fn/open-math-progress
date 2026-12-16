import Least
namespace A282161.Rotate

lemma norm_prime {p : ℕ} (hp : p.Prime) (hi : ¬Inert p) :
    ∃ r s e : ℕ, (e=1 ∨ e=2) ∧ r^2+5*s^2=e*p := by
  obtain ⟨a,b,h⟩ := prime_root hp hi
  obtain ⟨x,y,he⟩ := binary_reduce p p a b 1 0 (by exact_mod_cast hp.pos)
    (by zify at h; linarith) le_rfl
  simp only [Binary, one_pow, zero_pow (by decide : 2 ≠ 0), mul_one, mul_zero, add_zero] at he
  rcases he with h|h
  · refine ⟨x.natAbs,y.natAbs,1,.inl rfl,?_⟩
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    linarith
  · refine ⟨x.natAbs,y.natAbs,2,.inr rfl,?_⟩
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    linarith

lemma rotor {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5) (hi : ¬Inert p) :
    ∃ h k : ℕ, h^2+5*k^2=p^2 ∧ 0<k ∧ ¬p ∣ h := by
  obtain ⟨r,s,e,he,hr⟩ := norm_prime hp hi
  have hp2 : 2<p := by have := hp.two_le;rw [Nat.odd_iff] at ho;omega
  have h5' : ¬5 ∣ p := by
    intro hd
    exact h5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp hd).symm
  have hrp : 0<r := by
    by_contra! h
    have hd : 5 ∣ e*p := by rw [← hr,show r=0 by omega];simp
    have := ((by decide : Nat.Prime 5).dvd_mul.mp hd).resolve_right h5'
    omega
  have hsp : 0<s := by
    by_contra! h
    simp [show s=0 by omega] at hr
    have hd := hp.dvd_of_dvd_pow (show p ∣ r^2 from hr.symm ▸ dvd_mul_left p e)
    have := Nat.le_of_dvd hrp hd
    rcases he with rfl|rfl <;> nlinarith
  have hdiv : e ∣ ((r:ℤ)^2-5*s^2).natAbs ∧ e ∣ 2*r*s := by
    rcases he with rfl|rfl
    · simp
    have hz : (r:ℤ)^2+5*s^2=2*p := by exact_mod_cast hr
    exact ⟨by omega, by rw [mul_assoc];exact dvd_mul_right _ _⟩
  obtain ⟨⟨h,hh⟩,⟨k,hk⟩⟩ := hdiv
  have hpos : 0<k := by have : 0<2*r*s := by positivity
                        rw [hk] at this; exact Nat.pos_of_mul_pos_left this
  have heq : h^2+5*k^2=p^2 := by
    have hs : ((r:ℤ)^2-5*s^2).natAbs^2+5*(2*r*s)^2=(r^2+5*s^2)^2 := by
      apply Int.natCast_inj.mp
      push_cast [sq_abs]
      ring
    rw [hh,hk,hr] at hs
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0<e) 2)
    linear_combination hs
  refine ⟨h,k,heq,hpos,?_⟩
  intro hd
  have hle : h<p := by nlinarith
  have h0 : h=0 := Nat.eq_zero_of_dvd_of_lt hd hle
  have hdp : 5 ∣ p^2 := by rw [← heq,h0];simp
  exact h5' ((by decide : Nat.Prime 5).dvd_of_dvd_pow hdp)

lemma twice {p h k : ℕ} (hp : p.Prime) (ho : Odd p) (he : h^2+5*k^2=p^2)
    (hd : ¬p ∣ h) :
    (↑((h:ℤ)^2-5*k^2).natAbs:ℕ)^2+5*(2*h*k)^2=(p^2)^2 ∧
    ¬p ∣ ((h:ℤ)^2-5*k^2).natAbs := by
  have he' : (h:ℤ)^2+5*k^2=p^2 := by exact_mod_cast he
  constructor
  · apply Int.natCast_inj.mp
    push_cast [sq_abs]
    rw [← he']
    ring
  intro hdiv
  have hdiv' : (p:ℤ) ∣ (h:ℤ)^2-5*k^2 := Int.natAbs_dvd_natAbs.mp (by simpa using hdiv)
  have hdiv'' : (p:ℤ) ∣ 2*(h:ℤ)^2 := by
    rw [show 2*(h:ℤ)^2=((h:ℤ)^2-5*k^2)+p^2 by linarith]
    exact dvd_add hdiv' (dvd_pow_self _ (by decide))
  have h₁ : p ∣ 2*h^2 := by exact_mod_cast hdiv''
  have := (hp.dvd_mul.mp h₁).resolve_right (fun e => hd (hp.dvd_of_dvd_pow e))
  have := Nat.le_of_dvd (by decide : 0<2) this
  have := hp.two_le
  rw [Nat.odd_iff] at ho
  omega

lemma wide_rotor {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5) (hi : ¬Inert p) :
    ∃ H K q l : ℕ, H^2+5*K^2=q^2 ∧ p ∣ q ∧ q*l=p^2 ∧ ¬p ∣ H ∧ q ≤ 2*H := by
  obtain ⟨h,k,he,-,hd⟩ := rotor hp ho h5 hi
  by_cases hb : p ≤ 2*h
  · exact ⟨h,k,p,p,he,dvd_refl _,by ring,hd,hb⟩
  obtain ⟨h₂,h₃⟩ := twice hp ho he hd
  refine ⟨_,_,p^2,1,h₂,dvd_pow_self _ (by decide),by simp,h₃,?_⟩
  have e : (h:ℤ)^2-5*k^2=(↑(h^2:ℕ):ℤ)-5*↑(k^2:ℕ) := by push_cast;rfl
  have : 4*h^2 < p^2 := by nlinarith
  omega

lemma wide_bound {H K q u w D : ℕ} (he : H^2+5*K^2=q^2) (hh : q ≤ 2*H)
    (hu : 2*D ≤ u) (hw : 16*D ≤ 4*u+15*w) : 2*D*q ≤ H*u+5*K*w := by
  have h : 3*q ≤ 3*H+4*K := by
    by_contra! hc
    nlinarith [show 0 ≤ (q-H:ℤ)*(2*H-q) by
      apply mul_nonneg <;> omega, Nat.pow_le_pow_left hc.le 2]
  have h₁ := Nat.mul_le_mul_right w h
  have h₂ := Nat.mul_le_mul_right (q-H) hw
  have h₃ := Nat.mul_le_mul_right (2*H-q) hu
  have hle : H ≤ q := by nlinarith
  zify [hle,hh] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]
lemma rotate {p q H K u w : ℕ} (hp : p.Prime) (hd : p ∣ q)
    (hh : ¬p ∣ H) (he : H^2+5*K^2=q^2) (hn : ¬p ∣ u^2+5*w^2) :
    ∃ v z : ℕ, v=H*u+5*K*w ∧ v^2+5*z^2=q^2*(u^2+5*w^2) ∧ 0<z ∧ ¬p ∣ v := by
  have hprod : ¬p ∣ H^2*(u^2+5*w^2) := by
    intro h
    exact hh (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_right hn))
  have hq : p ∣ q^2 := hd.trans (dvd_pow_self _ (by decide))
  refine ⟨_,((H:ℤ)*w-K*u).natAbs,rfl,?_,?_,?_⟩
  · rw [← he]
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    ring
  · by_contra! h
    have h' : H*w=K*u := by
      have : (H:ℤ)*w=K*u := by omega
      exact_mod_cast this
    apply hprod
    rw [show H^2*(u^2+5*w^2)=q^2*u^2 by
      rw [← he,show H^2*(u^2+5*w^2)=H^2*u^2+5*(H*w)^2 by ring,h'];ring]
    exact dvd_mul_of_dvd_left hq _
  · intro h
    have h₁ : p ∣ (H*u+5*K*w)*(H*u) := dvd_mul_of_dvd_left h _
    have h₂ : p ∣ (H*u+5*K*w)*(5*K*w) := dvd_mul_of_dvd_left h _
    have h₃ : p ∣ q^2*(5*w^2) := dvd_mul_of_dvd_left hq _
    have h₄ : H^2*(u^2+5*w^2)+(H*u+5*K*w)*(5*K*w) =
        (H*u+5*K*w)*(H*u)+q^2*(5*w^2) := by rw [← he];ring
    exact hprod ((Nat.dvd_add_left h₂).mp (by rw [h₄];exact dvd_add h₁ h₃))
end A282161.Rotate
