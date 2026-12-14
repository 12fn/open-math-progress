import Smooth

namespace ArchimedesCount
open OMA.S_oeis_a244644

noncomputable def theta (i r : ℕ) : ℝ :=
  Real.pi/3 * ((5:ℝ)^i/(2:ℝ)^r)^(1/3:ℝ)

theorem theta_cube (i r : ℕ) :
    (theta i r)^3 = (Real.pi/3)^3 * (5:ℝ)^i/2^r := by
  have hb : 0 ≤ (5:ℝ)^i / 2^r := by positivity
  rw [theta,mul_pow]
  have h : ((((5:ℝ)^i)/2^r)^(1/3:ℝ))^((3:ℕ):ℝ) = ((5:ℝ)^i)/2^r := by
    rw [← Real.rpow_mul hb]
    norm_num
  rw [← Real.rpow_natCast ((((5:ℝ)^i)/2^r)^(1/3:ℝ)) 3,h]; ring

theorem theta_half {i r : ℕ} (hr : r < 3) : 1/2 < theta i r := by
  have hr' : (2:ℝ)^r ≤ (2:ℝ)^2 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hi := one_le_pow₀ (by norm_num : 1 ≤ (5:ℝ)) (n := i)
  have hp : (1:ℝ)^3 < (Real.pi/3)^3 := by gcongr; linarith [Real.pi_gt_three]
  have hpos : 0 ≤ theta i r := by unfold theta; positivity
  have hp' := mul_lt_mul_of_pos_right hp (by positivity : 0 < (5:ℝ)^i)
  have h : (1/2:ℝ)^3 < (theta i r)^3 := by
    rw [theta_cube]
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  exact lt_of_not_ge fun hn => h.not_ge (pow_le_pow_left₀ hpos hn 3)

theorem exceptional_approx {n : ℕ} (he : a n ≠ K n) :
    let h := n/3
    let j := (mExp n+2)/3
    let θ := theta (n%3) ((mExp n+2)%3)
    let x := (2:ℝ)^j/(5:ℝ)^h
    0 < x-θ ∧ x-θ < 1/((5:ℝ)^h)^4 := by
  let h := n/3
  let i := n%3
  let j := (mExp n+2)/3
  let r := (mExp n+2)%3
  let P := (2:ℝ)^j
  let Q := (5:ℝ)^h
  let x := P/Q
  let θ := theta i r
  change 0 < x-θ ∧ x-θ < 1/Q^4
  have hn : 3*h+i = n := by dsimp [h,i]; omega
  have hm : 3*j+r = mExp n+2 := by dsimp [j,r]; omega
  have hq : 0 < Q := by dsimp [Q]; positivity
  have hx : 0 < x := by dsimp [x,P]; positivity
  have ht : 1/2 < θ := theta_half (Nat.mod_lt _ (by decide))
  have hp : P^3*(2:ℝ)^r = 4*(2:ℝ)^(mExp n) := by
    dsimp [P]; rw [← pow_mul, ← pow_add, Nat.mul_comm j 3, hm,pow_add]; ring
  have h5 : Q^3*(5:ℝ)^i = (5:ℝ)^n := by
    dsimp [Q]; rw [← pow_mul,← pow_add,Nat.mul_comm h 3,hn]
  have hid : (x^3-θ^3)*(Q^3*2^r) = 4*((2:ℝ)^(mExp n)-A*5^n) := by
    dsimp only [x,θ]
    rw [theta_cube,div_pow]
    have hc : (Real.pi/3)^3 = 4*A := by unfold A; ring
    rw [hc,mul_sub,←hp,←h5]
    field_simp
    <;> ring
  have hwin := smooth_window he
  have hd : 0 < Q^3*(2:ℝ)^r := by positivity
  have hcube : 0 < x^3-θ^3 := (mul_pos_iff_of_pos_right hd).mp (hid ▸ (mul_pos (by norm_num) hwin.1))
  have hxt : θ < x := lt_of_not_ge fun hh => (sub_pos.mp hcube).not_ge (pow_le_pow_left₀ hx.le hh 3)
  have hfac : (3/4:ℝ) < x^2+x*θ+θ^2 := by
    have hsq : (1/2:ℝ)^2 < θ^2 := by gcongr
    nlinarith [sq_nonneg (x-θ),mul_pos (sub_pos.mpr hxt) (by linarith : 0 < θ)]
  have hs : (x-θ)*(3/4) < x^3-θ^3 := by
    nlinarith only [mul_lt_mul_of_pos_left hfac (sub_pos.mpr hxt)]
  have hupper : 9*((2:ℝ)^n)*(x^3-θ^3)*(Q^3*2^r) < 4 := by
    have hu := (lt_div_iff₀ (by positivity)).mp hwin.2
    have h := congrArg ((9*(2:ℝ)^n)*·) hid
    nlinarith only [hu,h]
  have hqle : Q ≤ (2:ℝ)^n := calc
    (5:ℝ)^h ≤ ((2:ℝ)^3)^h := by gcongr <;> norm_num
    _ = (2:ℝ)^(3*h) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  have hsmall : (x^3-θ^3)*Q^4*9 < 4 := calc
    _ = 9*Q*(x^3-θ^3)*(Q^3*1) := by ring
    _ ≤ 9*(2:ℝ)^n*(x^3-θ^3)*(Q^3*2^r) := by gcongr
    _ < 4 := hupper
  refine ⟨sub_pos.mpr hxt,(lt_div_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [hsmall,mul_lt_mul_of_pos_right hs (by positivity : 0 < Q^4)]

end ArchimedesCount
