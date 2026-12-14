import Radical

namespace ArchimedesCount
open OMA.S_oeis_a244644

theorem digit_block_of_exception {n : ℕ} (he : a n ≠ K n) (h : ℕ)
    (hs : (5:ℝ)^h ≤ 9*2^n) :
    ⌊A*(5:ℝ)^(n+h)⌋₊ + 1 = 2^(mExp n)*5^h := by
  have hw := smooth_window he
  have hlt : (2^(mExp n) - A*(5:ℝ)^n) * 5^h < 1 := calc
    _ ≤ (2^(mExp n) - A*(5:ℝ)^n) * (9*2^n) := mul_le_mul_of_nonneg_left hs hw.1.le
    _ < 1 := (lt_div_iff₀ (by positivity)).mp hw.2
  have hpos := mul_pos hw.1 (by positivity : 0 < (5:ℝ)^h)
  rw [pow_add]
  let x := A * ((5:ℝ)^n*5^h)
  let z : ℕ := 2^(mExp n)*5^h
  change ⌊x⌋₊ + 1 = z
  have hz : (z:ℝ) = (2:ℝ)^(mExp n)*5^h := by simp [z]
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hi := Nat.floor_le hx
  have hj := Nat.lt_floor_add_one x
  have hs1 : (⌊x⌋₊:ℝ) < (z:ℝ) := by
    dsimp only [x] at *
    nlinarith only [hi,hpos,hz]
  have hs2 : (z:ℝ) < (⌊x⌋₊:ℝ)+2 := by
    dsimp only [x] at *
    nlinarith only [hj,hlt,hz]
  have hs1' : ⌊x⌋₊ < z := by exact_mod_cast hs1
  have hs2' : z < ⌊x⌋₊+2 := by exact_mod_cast hs2
  omega

theorem digit_block_length {n : ℕ} (he : a n ≠ K n) :
    ⌊A*(5:ℝ)^(n+(n/3+1))⌋₊ + 1 = 2^(mExp n)*5^(n/3+1) := by
  apply digit_block_of_exception he
  have h1 : (5:ℝ)^(n/3) ≤ ((2:ℝ)^3)^(n/3) := by gcongr <;> norm_num
  rw [←pow_mul] at h1
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 3*(n/3) ≤ n by omega)
  rw [pow_succ]
  linarith [show (0:ℝ) < 2^n by positivity]

theorem necessary_rational_pi_gap (hmain : type_of% @OMA.S_oeis_a244644.main)
    (h j k : ℕ) (hkj : 2*(k+1)=3*(j+h))
    (hp : Real.pi < 3*((2:ℝ)^j/(5:ℝ)^h)) :
    (2/5)/(10:ℝ)^(3*h) - (3/50)/((10:ℝ)^(3*h))^2 < 3*((2:ℝ)^j/5^h) - Real.pi := by
  have hc : transition (3*h) k = 3*((2:ℝ)^j/(5:ℝ)^h) := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    change transition (3*h) k ^3 = (3*((2:ℝ)^j/5^h))^3
    rw [transition_cube, mul_pow, div_pow, ←pow_mul, ←pow_mul]
    have h4 : (4:ℝ)^(k+1) = (2:ℝ)^(3*(j+h)) := by
      rw [←hkj,pow_mul]; norm_num
    have hp2 : (2:ℝ)^(3*(j+h)) = 2^(j*3)*2^(3*h) := by
      rw [Nat.mul_add,pow_add,Nat.mul_comm 3 j]
    rw [pow_succ,hp2] at h4
    rw [show (10:ℝ)=2*5 by norm_num,mul_pow,Nat.mul_comm h 3]
    field_simp
    nlinarith only [h4]
  by_contra! hu
  apply disproof_of_radical (n:=3*h) (k:=k) (hc ▸ hp) _ hmain
  rw [hc]
  linarith

end ArchimedesCount
