import R5ao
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
open RootMoment (drift_split recips_upper worst)

def Quiet (n r : ℕ) := ∀ j ∈ Ico 692 10811, drift (slice r j) n ≤ 0.00000001

theorem Quiet.portion (hq : Quiet n r) (hr : 0 < r)
    (ha : 692 ≤ a) (hb : a ≤ b) (hu : b ≤ 10811) :
    drift (interval r a b) n ≤ (b:ℝ)*0.00000001 := by
  induction b,hb using Nat.le_induction with
  | base =>
    simp only [interval,Uniform.pool_sdiff,sdiff_self,drift]
    positivity
  | succ j hj ih =>
    rw [drift_split hr hj j.le_succ,Nat.cast_add,Nat.cast_one]
    have he := ih (by omega)
    have h₁ : drift (interval r j (j+1)) n ≤ 0.00000001 :=
      hq j (mem_Ico.mpr ⟨ha.trans hj,hu⟩)
    linarith only [he,h₁]

theorem rate_eq (n r a b : ℕ) : ∑ p ∈ interval r a b, rate n p =
    drift (interval r a b) n + recips r a b := by
  simp only [drift,RootMoment.bias_eq,sum_sub_distrib,recips,sub_add_cancel]

theorem Quiet.total (hq : Quiet n r) (hg : SetUp Y r)
    (ha : 692 ≤ a) (hb : a ≤ b) (hu : b ≤ 10811) {x : ℝ} (hx : (b:ℝ) ≤ x*a) :
    ∑ p ∈ interval r a b, rate n p ≤ Real.log x/2+0.00001+(b:ℝ)*0.00000001 := by
  have he := recips_upper hg.pos hg.large_r (by omega : 1 ≤ a) hb hx
  rw [rate_eq]
  linarith only [he,hq.portion hg.pos ha hb hu]

theorem Quiet.mild (hq : Quiet n r) (hg : SetUp Y r) : Mild n r := by
  intro i hi
  have ha := d_low (i:=i+1) hi
  have he : dAt (i+1) ≤ dAt i := d_order (Nat.le_succ i)
  have ht := d_high i
  have hp : 0 < (dAt (i+1):ℝ) :=
    by exact_mod_cast (show 0 < dAt (i+1) by omega)
  have hv := hq.total hg ha he (by omega) (div_mul_cancel₀ (dAt i:ℝ) hp.ne').symm.le
  have hl := Real.log_le_sub_one_of_pos (div_pos
    (by exact_mod_cast (show 0 < dAt i by omega) : 0 < (dAt i:ℝ)) hp)
  change (∑ p ∈ interval r (dAt (i+1)) (dAt i), rate n p) ≤ _
  rw [expected]
  linarith only [hv,hl,show (dAt i:ℝ) ≤ 1000 by exact_mod_cast ht]

theorem logs : Real.log 3.63 + Real.log 10.811 ≤ 3.671 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (3.63*10.811)^3/2^16)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow,
    Nat.cast_ofNat,Nat.cast_ofNat] at ht
  linarith only [ht,Real.log_two_lt_d9]

theorem Quiet.small (hq : Quiet n r) (hg : SetUp Y r) :
    prediction n (last r) (middle r) (top r) ≤ 0.918 := by
  have ha := hq.total hg (a:=1000) (b:=3630) (x:=3.63)
    (by decide) (by decide) (by decide) (by norm_num)
  have hb := hq.total hg (a:=1000) (b:=10811) (x:=10.811)
    (by decide) (by decide) (by decide) (by norm_num)
  change ((∑ p ∈ interval r 1000 3630, rate n p) +
    ∑ p ∈ interval r 1000 10811, rate n p)/2 ≤ _
  push_cast at ha hb
  linarith only [ha,hb,logs]

end
end Calibrated



end A262954
