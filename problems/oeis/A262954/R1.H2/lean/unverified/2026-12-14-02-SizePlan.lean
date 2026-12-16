import DriftTest
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}

structure LargeAt (n w : ℕ) : Prop where
  wide : 64 ≤ w
  low : 2^30*w^2 ≤ bits n
  high : bits n ≤ 2^w

def rankBits (n : ℕ) := Nat.log 2 (bits n)+1
theorem square_floor (hw : 64≤w) : 2^30*w^2 ≤ 2^(w-1) := by
  induction w,hw using Nat.le_induction with
  | base => decide
  | succ w hw ih =>
    rw [Nat.add_sub_cancel,show (2:ℕ)^w = 2^(w-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    exact le_trans (by nlinarith : 2^30*(w+1)^2 ≤ 2^30*w^2*2) (Nat.mul_le_mul_right _ ih)

theorem make_large (hw : 64≤rankBits n) : LargeAt n (rankBits n) :=
  ⟨hw,(square_floor hw).trans (Nat.pow_log_le_self _ (Nat.succ_pos _).ne'),
    (Nat.lt_pow_succ_log_self (by decide) _).le⟩

theorem LargeAt.linear (g : LargeAt n w) : 2^30*w ≤ bits n := by
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) w)).trans g.low

theorem bits_low (n : ℕ) : 2^(bits n - 1) ≤ 8*n+1 := Nat.pow_log_le_self _ (by omega)

theorem LargeAt.big (g : LargeAt n w) : 40000000<n := by
  have hl := g.linear
  have hw := g.wide
  have h := (Nat.pow_le_pow_right (by decide : 0<2) (show 30≤bits n-1 by omega)).trans
    (bits_low n)
  omega

theorem LargeAt.lower (g : LargeAt n w) : 2^(bits n) ≤ 32*n := by
  have h := bits_low n
  have := g.big
  unfold bits at *
  rw [Nat.add_sub_cancel] at h
  rw [pow_succ]
  omega

theorem LargeAt.grid (g : LargeAt n w) : Wide.grid n ≠ 1 := by
  intro he
  have hl := g.linear
  have hw := g.wide
  have h := Wide.grid_large n
  rw [he,mul_one] at h
  have hz : 3072*bits n ≤ 2^(12+w) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by decide) g.high
  have hu := (Nat.mul_lt_mul_of_pos_left (h.trans_le (Nat.pow_le_pow_left hz 4))
    (show 0<32 by decide))
  rw [show (32:ℕ)=2^5 by decide,← pow_mul,← pow_add] at hu
  exact (g.lower.trans_lt hu).not_ge (Nat.pow_le_pow_right (by decide) (by omega))

end
end A262954.Window
