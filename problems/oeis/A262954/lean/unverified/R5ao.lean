import R5an
open OMA.S_oeis_a262954
namespace A262954
namespace Calibrated
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}
open Progressions (Plan Can Test reach initial factor quota prediction)
open RootMoment (drift interval slice recips)
set_option exponentiation.threshold 65000
set_option maxRecDepth 4000

variable {R : ℕ}

def span (r : ℕ) := r^3610
def middle (r : ℕ) := r^3630
def top (r : ℕ) := r^10811
def bottom (r : ℕ) := (2*span r)^4

theorem bottom_pow (r : ℕ) : bottom r = 16*r^14440 := by
  rw [bottom,span,mul_pow,← pow_mul]
  rfl

theorem bottom_ge (r : ℕ) : r ≤ bottom r := by
  rw [bottom_pow]
  exact (Nat.le_self_pow (by decide : (14440:ℕ) ≠ 0) r).trans
    (Nat.le_mul_of_pos_left _ (by decide))

theorem bottom_mono : Monotone bottom := by
  intro a b h; rw [bottom_pow,bottom_pow]; gcongr

structure Strong (Y r : ℕ) : Prop extends SetUp Y r where
  huge : 2^14447 ≤ r
  enough : initial Y ≤ r

theorem Strong.mono (hg : Strong Y r) (hr : r ≤ R) : Strong Y R :=
  ⟨⟨hg.base,hg.large,hg.ge.trans hr⟩,hg.huge.trans hr,
    hg.enough.trans (by exact_mod_cast hr)⟩

theorem strong_start : ∃ Y r, Strong Y r := by
  obtain ⟨Y,hY⟩ := exists_nat_ge (Real.exp (100000*D))
  have hp := (Real.exp_pos _).trans_le hY
  have hl := Real.log_le_log (Real.exp_pos _) hY
  rw [Real.log_exp] at hl
  obtain ⟨R,hR⟩ := exists_nat_ge (initial Y)
  refine ⟨Y,Y+R+2^14447,⟨by exact_mod_cast hp,hl,?_⟩,Nat.le_add_left ..,?_⟩
  · exact le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  exact hR.trans (by exact_mod_cast (Nat.le_add_left R Y).trans (Nat.le_add_right _ (2^14447)))

theorem Strong.kilo (hg : Strong Y r) : 1000 ≤ r :=
  le_trans (by decide : 1000 ≤ 2^10) ((Nat.pow_le_pow_right
    (by decide : 0 < 2) (by decide : 10 ≤ 14447)).trans hg.huge)

theorem Strong.upper (hg : Strong Y r) (hn : n < bottom (r+1)) : 8*n+1 ≤ r^14441 := by
  have hu : r+1 ≤ 2*r := by have := hg.toSetUp.pos; omega
  rw [bottom_pow] at hn
  calc
    _ ≤ 128*(r+1)^14440 :=
      (show ∀ w : ℕ, n < 16*w → 8*n+1 ≤ 128*w by intros; omega) _ hn
    _ ≤ 128*(2*r)^14440 := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hu _)
    _ = 2^14447 * r^14440 := by
      rw [mul_pow,← mul_assoc,show (128:ℕ)=2^7 by decide,← pow_add]
    _ ≤ r*r^14440 := Nat.mul_le_mul_right _ hg.huge
    _ = _ := (pow_succ' r 14440).symm

theorem Strong.cover (hg : Strong Y r) (hn : n < bottom (r+1)) :
    8*n+1 ≤ middle r * top r := by
  rw [middle,top,← pow_add]
  exact hg.upper hn


theorem Strong.reach_bound (hg : Strong Y r) : reach Y (W₀ r) ≤ (r:ℝ)^3605 := by
  rw [reach,W₀,show 3604*Real.log r = ((3604:ℕ):ℝ)*Real.log r by rw [Nat.cast_ofNat],
    Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hg.toSetUp.pos),pow_succ' (r:ℝ) 3604]
  exact mul_le_mul_of_nonneg_right hg.enough (pow_nonneg (Nat.cast_nonneg _) _)

theorem SetUp.B_square (hg : SetUp Y r) : B (last r)^2 ≤ r := by
  have hl := hg.starts.trans hg.ends
  have hr : 0 < last r := hg.base.trans_le hl
  have hz := hg.large.trans (Real.log_le_log (by exact_mod_cast hg.base)
    (by exact_mod_cast hl : (Y:ℝ) ≤ last r))
  have hh := B_log hr hz
  rw [show Real.log (last r) = 1000*Real.log r by
    rw [last,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]] at hh
  have hb := B_pos (last r)
  rw [← Real.log_le_log_iff (pow_pos hb 2) (by exact_mod_cast hg.pos),
    Real.log_pow,Nat.cast_ofNat]
  linarith only [hh]

theorem Strong.room (hg : Strong Y r) :
    1000 * reach Y (W₀ r) * B (last r)^2 ≤ span r := by
  have ha : 0 < reach Y (W₀ r) := mul_pos (Progressions.initial_pos _) (Real.exp_pos _)
  have hp : (1:ℝ) ≤ r := by exact_mod_cast hg.toSetUp.pos
  rw [span,Nat.cast_pow]
  calc
    _ ≤ (r:ℝ) * r^3605 * r :=
      mul_le_mul (mul_le_mul (by exact_mod_cast hg.kilo) hg.reach_bound ha.le (Nat.cast_nonneg _))
        hg.toSetUp.B_square (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _))
    _ = (r:ℝ)^3607 := by rw [← pow_succ',← pow_succ]
    _ ≤ _ := pow_le_pow_right₀ hp (by decide)

theorem Strong.size (hg : Strong Y r) : 1000 * B (last r) ≤ span r := by
  have hr : 1 ≤ reach Y (W₀ r) :=
    one_le_mul_of_one_le_of_one_le (Progressions.initial_ge Y)
      (Real.one_le_exp (mul_nonneg (by norm_num) hg.toSetUp.lpos.le))
  exact (mul_le_mul (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 1000) hr)
    (le_self_pow₀ (B_ge _) (by decide : 2 ≠ 0)) (B_pos _).le
    (mul_nonneg (by norm_num) (zero_le_one.trans hr))).trans hg.room

theorem Strong.test (hg : Strong Y r) (hl : bottom r ≤ n) (hu : n < bottom (r+1))
    (hm : Mild n r) (hp : prediction n (last r) (middle r) (top r) ≤ 0.918) :
    Test n (span r) Y (first r) (last r) (middle r) (top r) (W₀ r) :=
  ⟨hl,Nat.pow_le_pow_right hg.toSetUp.pos (by decide : 3630 ≤ 10811),hg.cover hu,
    hg.toSetUp.plan _,hg.toSetUp.plan _,hg.toSetUp.factor_bound _ hm,
    hg.toSetUp.factor_bound _ hm,hp,hg.size,hg.room⟩

end
end Calibrated



end A262954
