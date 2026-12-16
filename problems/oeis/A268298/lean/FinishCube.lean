import CubeIn
open Finset OMA.S_oeis_a268298
namespace A268298

lemma cube_eliminate {p u v : ℤ} (hp : 0 < p) (hv : v+2*p+u=p^2)
    (he : 2*(2*p+u)*(p^2*(1+p*(v+1))+p^2*v) ≡ p^2*(2-3*p) [ZMOD p^4]) :
    p^2 ∣ 2*(u^2-u+1)+p*(8*u-9) := by
  obtain ⟨z,hz⟩ := he.dvd
  have h : 2-3*p-2*(2*p+u)*(1+p*(v+1)+v) = p^2*z := by
    apply mul_left_cancel₀ (by positivity : p^2 ≠ 0)
    linear_combination hz
  refine ⟨(1-p)*z+4*p+2*u-11-2*(2*p+u)*(v+1),?_⟩
  linear_combination (1-p)*h + 2*(2*p+u)*hv

lemma cube_impossible {p u : ℤ} (hp : p ≡ 7 [ZMOD 9]) (hu : u ≡ 3 [ZMOD 9])
    (hu0 : 0 < u) (hu' : 2*u < p) (hd : p^2 ∣ 2*(u^2-u+1)+p*(8*u-9)) : False := by
  obtain ⟨j,hj⟩ := hd
  have hu3 : 3 ≤ u := by rw [Int.ModEq] at hu;omega
  have hj0 : 0 < j := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) hn]
  have hj5 : j < 5 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg p),mul_pos hu0 (show 0 < p-2*u by omega),
      mul_pos (by omega : 0 < p) (show 0 < p-2*u by omega)]
  have hc := ((((hu.pow 2).sub hu).add_right 1).mul_left 2).add
    (hp.mul ((hu.mul_left 8).sub_right 9))
  rw [hj] at hc
  have h := ((hp.pow 2).mul_right j).symm.trans hc
  rw [Int.ModEq] at h
  omega
#print axioms cube_impossible

theorem cofactor_cube {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^3) ≠ 1 := by
  intro he
  have hp' := cube_big hp hp3 he
  have ho := hp.odd_of_ne_two (by omega)
  have hc := cofactor_cube_digit hp hp3 he
  obtain ⟨v,u,hv,heq,hu,hu9,huo⟩ := cube_variables hp hp3 he
  obtain ⟨ht,ht',hh,_⟩ := cube_equation hp hp3 he
  have hu0 : 0 < u := by obtain ⟨r,hr⟩ := huo;omega
  have htp : p < 3^(k+1) := by
    have := Nat.pow_le_pow_left hp' 2
    nlinarith [Nat.mul_le_mul_right p this]
  have hpu : p^3+1-3^(k+1)=p*(2*p+u) := by
    have hl := congrArg (p * ·) heq
    rw [Nat.sub_eq_iff_eq_add (by omega)]
    nlinarith
  rw [hpu] at hh
  have h := ((cube_first hp ho hv).add (cube_second hp ho hv htp)).mul_left
    (2*(2*(p:ℤ)+u))
  rw [← Nat.cast_add,hh] at h
  have hd := cube_eliminate (p:=(p:ℤ)) (u:=(u:ℤ)) (v:=(v:ℤ)) (by omega)
    (by exact_mod_cast heq) (h.symm.trans (cube_end_expansion hp ho huo (by omega)))
  apply cube_impossible _ _ (by omega) (by omega) hd
  · exact_mod_cast hc
  · exact_mod_cast hu9
#print axioms cofactor_cube
