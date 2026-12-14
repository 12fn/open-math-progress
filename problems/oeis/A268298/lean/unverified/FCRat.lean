import LocalLevel
open Finset OMA.S_oeis_a268298
namespace A268298

lemma slope_rat_cop {g h : ℕ} (hg : 0 < g) (hh : g < h) (hc : g.Coprime h) :
    bellSlope ((h:ℝ)/g) ≠ 0 := by
  intro he
  have hh' := hg.trans hh
  have hd := Nat.sub_pos_of_lt hh
  have hg' : (0:ℝ)<g := by positivity
  have h1 : (h:ℝ)/g-1=↑(h-g:ℕ)/g := by
    rw [Nat.cast_sub hh.le,sub_div,div_self hg'.ne']
  unfold bellSlope at he
  rw [h1,Real.log_div (by positivity) hg'.ne',Real.log_div (by positivity) hg'.ne'] at he
  field_simp at he
  have hr : (↑(h-g:ℕ):ℝ)^(h+g) = (h:ℝ)^h * (g:ℝ)^g := by
    apply Real.log_injOn_pos (by rw [Set.mem_Ioi];positivity) (by rw [Set.mem_Ioi];positivity)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
      Nat.cast_add]
    linarith
  have hn : (h-g)^(h+g)=h^h*g^g := by exact_mod_cast hr
  have hdv : h ∣ (h-g)^(h+g) := by
    rw [hn];exact dvd_mul_of_dvd_left (dvd_pow_self _ hh'.ne') _
  have h2 := (((Nat.coprime_self_sub_left hh.le).mpr hc).symm.pow_right (h+g)).eq_one_of_dvd hdv
  omega

lemma slope_rat {g h : ℕ} (hg : 0 < g) (hh : g < h) :
    bellSlope ((h:ℝ)/g) ≠ 0 := by
  let m := g.gcd h
  have hm : 0 < m := Nat.gcd_pos_of_pos_left _ hg
  have hi : g/m*m=g := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hj : h/m*m=h := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hi0 : 0 < g/m := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hi;omega)
  have hij : g/m < h/m := (Nat.mul_lt_mul_right hm).mp (by rw [hi,hj];exact hh)
  have h1 : ((g/m:ℕ):ℝ)*m=g := by exact_mod_cast hi
  have h2 : ((h/m:ℕ):ℝ)*m=h := by exact_mod_cast hj
  rw [← h1,← h2,mul_div_mul_right _ _ (by positivity : (m:ℝ)≠0)]
  exact slope_rat_cop hi0 hij (Nat.coprime_div_gcd_div_gcd hm)
