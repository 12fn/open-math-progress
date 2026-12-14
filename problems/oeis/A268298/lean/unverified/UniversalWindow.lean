import UniversalSize
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxHeartbeats 500000 in
theorem separated_window {k M f g u v D T Q : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hu : u*v=M)
    (hc : (3^(k+1)*g=D ∧ f=T) ∨ (3^(k+1)*g=T ∧ f=D))
    (huq : min (3^(k+1)*v) u=Q)
    (hq : 256 ≤ Q) (ht : 9*Q ≤ T) (hD : 256*Q ≤ D) (hd : T < D)
    (hsmall : ∀ x y : ℕ, x*y=M → x ≠ f → x ≠ u → min (3^(k+1)*y) x < Q)
    (he : a (3^k*M) = 1) :
    2*D < 3*T ∧ 2*(D+1-T) < 5*Q ∧ (D ≤ 2*Q^2 → 2*Q < D+1-T) := by
  have htodd := (show Odd 3 by decide).pow (n:=k+1)
  have hodd {x y : ℕ} (hxy : x*y=M) : Odd x ∧ Odd (3^(k+1)*y) := by
    obtain ⟨a,b⟩ := Nat.odd_mul.mp (hxy.symm ▸ ho)
    exact ⟨a,htodd.mul b⟩
  have hmq {x y : ℕ} (hxy : x*y=M) : Odd (min (3^(k+1)*y) x) := by
    rcases min_choice (3^(k+1)*y) x with h|h
    · rw [h];exact (hodd hxy).2
    rw [h];exact (hodd hxy).1
  have hoq : Odd Q := huq ▸ hmq hu
  have hg := hodd hf
  have hlt : T+1 < D := by
    obtain ⟨a,ha⟩ := hg.1
    obtain ⟨b,hb⟩ := hg.2
    omega
  have hP : 3^(k+1)*M=T*D := by
    rw [← hf,mul_comm f,← mul_assoc]
    rcases hc with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] ; ring
  have htD : 2*D < 3*T := by
    by_contra! hn
    have hh : min (3^(k+1)*g) f=T := by omega
    have hg0 := (Nat.odd_mul.mp (hf.symm ▸ ho)).2.pos
    obtain ⟨x,y,hx,hy,hxy,hneg,hb⟩ := opposition h3 he (by omega : 1 < f) hg0 hf hh hP
      (by omega) hn
    have hb' := cutoff_bound (D:=T) (l:=D) (by omega)
    have hxf : x ≠ f := by
      rintro rfl
      have h := Nat.mul_left_cancel (by omega : 0 < x) (hxy.trans hf.symm)
      subst y
      exact (mul_self_nonneg _).not_gt hneg
    by_cases hxu : x=u
    · subst x
      have h := Nat.mul_left_cancel (by omega : 0 < u) (hxy.trans hu.symm)
      subst y
      omega
    have := hsmall x y hxy hxf hxu
    omega
  have hsmall' (x y : ℕ) (hxy : x*y=M) (hxf : x ≠ f) (hxu : x ≠ u) :
      min (3^(k+1)*y) x ≤ Q-2 := by
    obtain ⟨a,ha⟩ := hmq hxy
    obtain ⟨b,hb⟩ := hoq
    have := hsmall x y hxy hxf hxu
    omega
  have hs : 9*Q^2 ≤ D*T := by
    nlinarith [Nat.mul_le_mul (by omega : 9*Q ≤ D) (by omega : Q ≤ T)]
  have hbig : |G D T| = (D.choose (D+1-T) : ℤ) := by
    rw [G_F (by omega) hlt,F,abs_mul]
    simp only [abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
    rw [Nat.choose_symm_of_eq_add (show D=T-1+(D+1-T) by omega)]
  have hgi : |G (3^(k+1)*g) f| = (D.choose (D+1-T) : ℤ) := by
    rcases hc with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h,h'];exact hbig
    rw [h,h',G_swap,abs_neg];exact hbig
  have hh := two_term_compare ho.pos h3 hf hu hc huq (by omega) (by omega) (by omega)
    hlt hs hsmall' he
  have hl : D*T=Q*max (3^(k+1)*v) u := by
    rw [mul_comm D,← hP,← hu,← huq,min_mul_max]
    ring
  rw [hgi,mag_prod (by omega : 0 < Q) hl] at hh
  exact ⟨htD,universal_upper (h:=D+1-T) hq hoq (by omega) hd htD hl (by omega)
    (by exact_mod_cast hh.2),fun h => universal_lower (h:=D+1-T) hq (by omega) h hd hl
    (by omega) (by exact_mod_cast hh.1)⟩
#print axioms separated_window
