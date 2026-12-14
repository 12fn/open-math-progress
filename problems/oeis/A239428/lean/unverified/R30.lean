import R29
namespace A239428.Wide
open OMA.S_oeis_a239428
open Triple (order order_tends count)
open Filter Finset

theorem choose_r {L k d : ℕ} (hl : 0 < L) (hk : 1 ≤ k) (hb : L^8 ≤ k)
    (hd : d^16 ≤ k) :
    ∃ r : ℕ, 1 ≤ r ∧ L*k < (r+1)^2 ∧ (r*d^3)^4 ≤ k^3 := by
  let r := Nat.sqrt (L*k)
  have hr : 1 ≤ r := Nat.le_sqrt.mpr (by rw [one_mul]; exact Nat.mul_pos hl hk)
  refine ⟨r,hr,Nat.lt_succ_sqrt' (L*k),?_⟩
  have hx : L^2*d^12 ≤ k := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      _ = L^8*(d^16)^3 := by ring
      _ ≤ k*k^3 := Nat.mul_le_mul hb (Nat.pow_le_pow_left hd 3)
      _ = k^4 := by ring
  have h := Nat.sqrt_le' (L*k)
  change r^2 ≤ L*k at h
  calc
    _ = (r^2)^2*d^12 := by ring
    _ ≤ (L*k)^2*d^12 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = k^2*(L^2*d^12) := by ring
    _ ≤ k^2*k := Nat.mul_le_mul_left _ hx
    _ = k^3 := by ring

theorem half_order {m t : ℕ} (hk : 1600 ≤ order m) (ht : m ≤ 2*t) :
    order m ≤ 2*order t := by
  have := Nat.log_le_self 2 m
  change order m ≤ m at this
  have hh := Nat.log_mono_right (b := 2) ht
  rw [mul_comm 2 t,Nat.log_mul_base (by decide) (by omega)] at hh
  change order m ≤ order t + 1 at hh
  omega

def Peak (B : ℝ) (t : ℕ) := B * (t:ℝ)^2 < count t ^ 2 * (order t:ℝ)^3

theorem peak_of_growth {A B : ℝ} {L m r t : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hL : 32*A^2*B < L) (hm : Four.High A m) (hk : 1600 ≤ order m)
    (hl : L*order m < (r+1)^2) (ht : m ≤ 2*t) (ht' : t ≤ m)
    (hg : ((r:ℝ)+1)*count m < 2*count t) : Peak B t := by
  have h₀ : (0:ℝ) < order m := by exact_mod_cast (by omega : 0 < order m)
  have ho : order m ≤ m := Nat.log_le_self _ _
  have h₁ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h₂ : (order m:ℝ) ≤ 2*order t := by exact_mod_cast half_order hk ht
  have h₃ : (L:ℝ)*order m < ((r:ℝ)+1)^2 := by exact_mod_cast hl
  have h₄ : (t:ℝ) ≤ m := by exact_mod_cast ht'
  have hv : 32*A^2*B*order m < ((r:ℝ)+1)^2 :=
    lt_trans (mul_lt_mul_of_pos_right hL h₀) h₃
  have h₅ : 32*A^2*B*order m*(t:ℝ)^2 <
      ((r:ℝ)+1)^2*(A*(order m:ℝ)^2*count m)^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₄ 2) (by positivity))
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right hv (by positivity : 0 < (m:ℝ)^2))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le (le_of_lt hm) 2) (by positivity)))
  have hc : 0 ≤ count m := Nat.cast_nonneg _
  have hx := pow_le_pow_left₀ (by positivity) hg.le 2
  have hy := pow_le_pow_left₀ h₀.le h₂ 3
  unfold Peak
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 32*A^2*(order m:ℝ) by positivity)
  linarith only [h₅,mul_le_mul_of_nonneg_right hx
    (show 0 ≤ A^2*(order m:ℝ)^4 by positivity),mul_le_mul_of_nonneg_right hy
    (show 0 ≤ A^2*(order m:ℝ)*(count t)^2 by positivity)]
end A239428.Wide
