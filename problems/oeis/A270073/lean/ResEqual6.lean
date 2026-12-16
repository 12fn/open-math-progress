import ResBound6
namespace FourSquareRefinement.Ratios
open Point Collision
variable {v u w : Point} {p m k j l d b c : ℤ}

lemma res_eq (h : Pair p m k j l d b c v u w) :
    (v.comb u (m*l-k*j) (-(m*b-2*d*j))).N=p*m*res m k j l d b ∧
    (v.comb u (m*l-k*j) (-(m*b-2*d*j))).Q=p*j*res m k j l d b := by
  rw [norm_comb,cone_expand,h.nv,h.nu,h.dv,h.qv,h.qu,h.bv,res]
  constructor <;> ring

lemma res_zero (h : Pair p m k j l d b c v u w) (hl : 80*m^2*k^2<p) :
    res m k j l d b = 0 := by
  have hpos := norm_nonneg (v.comb u (m*l-k*j) (-(m*b-2*d*j)))
  rw [(res_eq h).1] at hpos
  have hz := nonneg_of_mul_nonneg_right hpos (mul_pos h.hp h.hm)
  by_contra hh
  have : p≤res m k j l d b := Int.le_of_dvd (lt_of_le_of_ne hz (Ne.symm hh)) (res_dvd h)
  exact not_lt.mpr this ((res_bound h).trans_lt hl)

lemma rigid (h : Pair p m k j l d b c v u w) (hl : 80*m^2*k^2<p) :
    m*l=k*j ∧ m*b=2*d*j ∧ 2*d*l=k*b := by
  obtain ⟨e,z⟩ := res_eq h
  rw [res_zero h hl,mul_zero] at e z
  have hx := vanishing e z
  have he : v.comb v (m*l-k*j) 0 = u.comb u (m*b-2*d*j) 0 := by
    simp only [comb,Point.mk.injEq] at hx ⊢
    obtain ⟨a,b,c,d,e⟩ := hx
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  have hn := congrArg N he
  have hq := congrArg Q he
  simp only [norm_comb,cone_expand,h.nv,h.nu,h.qv,h.qu,mul_zero,zero_mul,add_zero,
    zero_pow (by decide : 2≠0)] at hn hq
  have hs : (m*l-k*j)^2*(m*l-k*j)=0 := by
    apply mul_left_cancel₀ h.hp.ne'
    linear_combination l*hn-k*hq
  have hr : m*l=k*j := sub_eq_zero.mp (by aesop)
  rw [hr,sub_self,zero_pow (by decide : 2≠0),zero_mul] at hn
  have hb : m*b=2*d*j := sub_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp hn.symm).resolve_right (mul_pos h.hp h.hk).ne'))
  refine ⟨hr,hb,mul_left_cancel₀ h.hm.ne' ?_⟩
  linear_combination 2*d*hr-k*hb

end FourSquareRefinement.Ratios
