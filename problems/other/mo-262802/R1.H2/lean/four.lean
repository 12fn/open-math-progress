import Mathlib
namespace Nonprimitive262802
theorem aux_polynomial {t P Q R : ℚ} (ht : 0 < t) (hts : t ≤ 1/16)
    (hp : P = 6 + 4*t + t^2) (hq : Q = 108 + 136*t + 66*t^2 + 12*t^3 + t^4)
    (hr : R = 72*P + t*Q) :
    6 ≤ P ∧ P ≤ 7 ∧ 0 < Q ∧ Q ≤ 128 ∧ 0 < R ∧ R ≤ 512 ∧ P^3 = 216 + t*R := by
  have p1 : 6 ≤ P := by rw [hp]; nlinarith
  have p2 : P ≤ 7 := by
    rw [hp]
    calc
      _ ≤ 6 + 4*(1/16:ℚ) + (1/16)^2 := by gcongr
      _ ≤ _ := by norm_num
  have q1 : 0 < Q := by rw [hq]; positivity
  have q2 : Q ≤ 128 := by
    rw [hq]
    calc
      _ ≤ 108 + 136*(1/16:ℚ) + 66*(1/16)^2 + 12*(1/16)^3 + (1/16)^4 := by gcongr
      _ ≤ _ := by norm_num
  refine ⟨p1, p2, q1, q2, ?_, ?_, ?_⟩
  · rw [hr]; have : 0 < P := by linarith
    positivity
  · rw [hr]
    nlinarith only [p2, mul_le_mul hts q2 q1.le (by norm_num : (0:ℚ) ≤ 1/16)]
  · rw [hr, hp, hq]; ring

theorem aux_identity {t u x v L M F P Q R : ℚ}
    (hu : u^3 = x*(1-v)) (hut : u^2*t = 1-v)
    (hl : L = M+F*v) (hm : M = u*P) (hp : P^3 = 216+t*R) (hr : R = 72*P + t*Q) :
    L^3 - 72*L - 216*x =
      u*t*Q + v*(F*(L^2+L*M+M^2-72) - u*R - 216*x) := by
  have e : M^3 = 216*x*(1-v) + u*(1-v)*R := by
    rw [hm, mul_pow, hp]
    linear_combination 216*hu + u*R*hut
  linear_combination (L^2+L*M+M^2-72)*hl + e + u*hr - 72*hm

theorem aux_estimate {t u x v L F : ℚ} (ht : 0 < t) (hts : t ≤ 1/16)
    (hu1 : 1 ≤ u) (hux : u ≤ x/16) (hut1 : u*t ≤ 1/4)
    (hv : 0 < v) (hf : 8*x ≤ F) (hfv : F*v*u^2 ≤ 9/64)
    (hu : u^3 = x*(1-v)) (hut : u^2*t = 1-v)
    (hl : L = u*(6+4*t+t^2) + F*v) :
    0 < L^3 - 72*L - 216*x ∧ L^3 - 72*L - 216*x < 64 := by
  let P := 6+4*t+t^2
  let Q := 108 + 136*t + 66*t^2 + 12*t^3 + t^4
  let R := 72*P + t*Q
  let M := u*P
  let S := L^2+L*M+M^2
  obtain ⟨hp1, hp2, hq1, hq2, hr1, hr2, hp⟩ :=
    aux_polynomial (P := P) (Q := Q) (R := R) ht hts rfl rfl rfl
  have u0 : 0 < u := by linarith only [hu1]
  have x0 : 0 < x := by linarith only [hu1, hux]
  have f0 : 0 < F := by linarith only [hf, x0]
  have m1 : 6 ≤ M := by
    dsimp [M]
    nlinarith only [hp1, hu1]
  have m2 : M ≤ 7*u := by
    dsimp [M]
    nlinarith only [mul_le_mul_of_nonneg_left hp2 u0.le]
  change L = M + F*v at hl
  have vf := mul_pos f0 hv
  have l1 : M ≤ L := by linarith only [hl, vf]
  have l2 : L ≤ 8*u := by
    have he := mul_le_mul_of_nonneg_left (show 1 ≤ u^2 by nlinarith only [hu1]) vf.le
    linarith only [he, hfv, hl, m2, hu1]
  have m0 : 0 < M := by linarith only [m1]
  have l0 := m0.trans_le l1
  have s1 : 108 ≤ S := by
    calc
      (108:ℚ) = 6^2+6*6+6^2 := by norm_num
      _ ≤ L^2+L*M+M^2 := by have := m1.trans l1; gcongr
  have s2 : S ≤ 192*u^2 := by
    calc
      L^2+L*M+M^2 ≤ (8*u)^2 + (8*u)*(8*u) + (8*u)^2 := by have := l1.trans l2; gcongr
      _ = _ := by ring
  have b1 : 0 ≤ F*(S-72) - u*R - 216*x := by
    have e1 := mul_le_mul_of_nonneg_left s1 f0.le
    have e2 := mul_le_mul_of_nonneg_left hr2 u0.le
    linarith only [e1, e2, hf, hux, x0]
  have b2 : F*(S-72) - u*R - 216*x ≤ F*(192*u^2) := by
    linarith only [mul_le_mul_of_nonneg_left s2 f0.le, mul_pos u0 hr1, f0, x0]
  rw [aux_identity hu hut hl (show M = u*P from rfl) hp (show R = 72*P+t*Q from rfl)]
  constructor
  · exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hv.le b1)
  · have he := mul_le_mul hut1 hq2 hq1.le (by norm_num : (0:ℚ) ≤ 1/4)
    change u*t*Q + v*(F*(S-72)-u*R-216*x) < 64
    linarith only [he, mul_le_mul_of_nonneg_left b2 hv.le, hfv]

theorem rational_estimate {x z : ℚ} (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x^2)
    (eqn : x^10 + (x+z)^4 = z^6) :
    let L := 2*(z^3 - x^5) - z - 4*x
    0 < L^3 - 72*L - 216*x ∧ L^3 - 72*L - 216*x < 64 := by
  have x0 : 0 < x := by linarith only [hx]
  have cub : x^5 < z^3 := by
    by_contra! hh
    have le := pow_le_pow_left₀ (by positivity : 0 ≤ z^3) hh 2
    linarith only [le, eqn, show 0 < (x+z)^4 by positivity]
  have large : 16*x ≤ z := by
    by_contra! hl
    have a := pow_lt_pow_left₀ hl hz0.le (by decide : (3:ℕ) ≠ 0)
    have b := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 64) hx 2
    linarith only [a, cub, mul_le_mul_of_nonneg_right b (show 0 ≤ x^3 by positivity)]
  let F := z^3-x^5
  let t := x/z
  let u := x^2/z
  let v := F/z^3
  have hf : 0 < F := sub_pos.mpr cub
  have fac : F*(z^3+x^5) = (x+z)^4 := by dsimp [F]; linear_combination -eqn
  have low : 8*x ≤ F := by
    apply le_of_mul_le_mul_right _ (show 0 < z^3 by positivity)
    have a := mul_le_mul_of_nonneg_left cub.le hf.le
    have b := pow_le_pow_left₀ hz0.le (show z ≤ x+z by linarith only [x0]) 4
    linarith only [a, b, fac, mul_le_mul_of_nonneg_right large (show 0 ≤ z^3 by positivity)]
  have high : F ≤ 3*z := by
    apply le_of_mul_le_mul_right _ (show 0 < z^3 by positivity)
    have a := pow_le_pow_left₀ (show 0 ≤ x+z by positivity)
      (show x+z ≤ 17/16*z by linarith only [large]) 4
    linarith only [a, fac, show 0 < F*x^5 by positivity, show 0 < z^4 by positivity]
  have ht : 0 < t := div_pos x0 hz0
  have hts : t ≤ 1/16 := (div_le_iff₀ hz0).mpr (by linarith only [large])
  have hux : u ≤ x/16 := (div_le_iff₀ hz0).mpr (by
    linarith only [mul_le_mul_of_nonneg_left large x0.le])
  have u1 : 1 ≤ u := (le_div_iff₀ hz0).mpr (by linarith only [hz])
  have hu : u^3 = x*(1-v) := by dsimp [u, v, F]; field_simp; ring
  have hut : u^2*t = 1-v := by dsimp [u, t, v, F]; field_simp; ring
  have hv : 0 < v := div_pos hf (by positivity)
  have small : u*t ≤ 1/4 := by
    have a := mul_le_mul_of_nonneg_right (show u^2*t ≤ 1 by linarith only [hut,hv]) ht.le
    nlinarith only [a, hts, sq_nonneg (u*t-1/4)]
  have vf : F*v*u^2 ≤ 9/64 := by
    calc
      _ = (F/z)^2 * (u^2/z) := by dsimp [v]; field_simp
      _ ≤ 3^2 * (1/64) := by
        have f3 : F/z ≤ 3 := (div_le_iff₀ hz0).mpr high
        have u2 : u^2/z ≤ 1/64 := by
          dsimp [u]
          field_simp
          linarith only [cub, mul_le_mul_of_nonneg_right hx (show 0 ≤ x^4 by positivity)]
        gcongr
      _ = 9/64 := by norm_num
  apply aux_estimate ht hts u1 hux small hv low vf hu hut
  dsimp [u, t, v, F]
  field_simp
  linear_combination -eqn

theorem large_multiple {w : ℕ} {E J D : ℤ} (hw : 1 < w) (he : 0 < E)
    (eqn : E = (w:ℤ)^6 * J + 72*(w:ℤ)^3 * D) : 64 ≤ E := by
  by_cases h2 : w = 2
  · subst w
    apply Int.le_of_dvd he
    exact ⟨J + 9*D, by rw [eqn]; norm_num; ring⟩
  by_cases h3 : w = 3
  · subst w
    have h : (81:ℤ) ∣ E := ⟨9*J + 24*D, by rw [eqn]; norm_num; ring⟩
    exact le_trans (by decide : (64:ℤ) ≤ 81) (Int.le_of_dvd he h)
  have h : (w:ℤ)^3 ∣ E := ⟨(w:ℤ)^3*J + 72*D, by rw [eqn]; ring⟩
  have low : (64:ℤ) ≤ (w:ℤ)^3 := by
    exact_mod_cast Nat.pow_le_pow_left (show 4 ≤ w by omega) 3
  exact low.trans (Int.le_of_dvd he h)

theorem large_four_six {w x z X Z D : ℕ} (hw : 1 < w) (hx : 64 ≤ x)
    (hz0 : 0 < z) (hz : z ≤ x^2)
    (ex : x = w^2 * X) (ez : z = w^2 * Z) (ed : x+z = w^3 * D)
    (eqn : x^10 + (x+z)^4 = z^6) : False := by
  let F := (z:ℤ)^3-(x:ℤ)^5
  let L := 2*F-z-4*x
  let E := L^3-72*L-216*x
  have bounds : 0 < E ∧ E < 64 := by
    have a := rational_estimate (x := x) (z := z) (by exact_mod_cast hx)
      (by exact_mod_cast hz0) (by exact_mod_cast hz) (by exact_mod_cast eqn)
    dsimp [E,L,F]
    dsimp only at a
    exact_mod_cast a
  let K := (Z:ℤ)^3 - (w:ℤ)^4*X^5
  let J := 2*(w:ℤ)^4*K - Z - 4*X
  have eF : F = (w:ℤ)^6*K := by dsimp [F,K]; rw [ex,ez]; push_cast; ring
  have eL : L = (w:ℤ)^2*J := by dsimp [L,J]; rw [eF,ex,ez]; push_cast; ring
  have ed' : (x:ℤ)+z = (w:ℤ)^3*D := by exact_mod_cast ed
  have eE : E = (w:ℤ)^6*(J^3 - 144*K) + 72*(w:ℤ)^3*D := by
    calc
      E = L^3 + 72*((x:ℤ)+z) - 144*F := by dsimp [E,L]; ring
      _ = _ := by rw [eL, eF, ed']; ring
  exact (large_multiple hw bounds.1 eE).not_gt bounds.2

theorem small_four_six {x z : ℕ} (h4 : 4 ≤ x) (hx : x < 64) (hz : z ≤ x^2)
    (eqn : x^10 + (x+z)^4 = z^6) : False := by
  let roots : List ℕ := [0, 1, 3, 6, 10, 14, 19, 25, 32, 38, 46, 54, 62, 71, 81, 91, 101, 112, 123, 135, 147, 159, 172, 186, 199, 213, 228, 243, 258, 273, 289, 305, 322, 339, 356, 374, 392, 410, 429, 448, 467, 487, 507, 527, 548, 569, 590, 612, 633, 656, 678, 701, 724, 747, 771, 795, 819, 844, 869, 894, 919, 945, 971, 997]
  have table : ∀ i : Fin 64, 4 ≤ i.val →
      let k := roots[i.val]?.getD 0
      k^6 ≤ i.val^10 ∧ i.val^10+(i.val+i.val^2)^4 < (k+2)^6 ∧
        i.val^10+(i.val+(k+1))^4 ≠ (k+1)^6 := by
    unfold roots
    decide +kernel
  let k := roots[x]?.getD 0
  obtain ⟨low, high, bad⟩ :
      k^6 ≤ x^10 ∧ x^10+(x+x^2)^4 < (k+2)^6 ∧
        x^10+(x+(k+1))^4 ≠ (k+1)^6 := table ⟨x, hx⟩ h4
  have hp : 0 < (x+z)^4 := by positivity
  have a := Nat.pow_le_pow_left (Nat.add_le_add_left hz x) 4
  have e1 := (Nat.pow_lt_pow_iff_left (by decide : 6 ≠ 0)).mp (show k^6 < z^6 by omega)
  have e2 := (Nat.pow_lt_pow_iff_left (by decide : 6 ≠ 0)).mp (show z^6 < (k+2)^6 by omega)
  exact bad (by rwa [show k+1 = z by omega])

