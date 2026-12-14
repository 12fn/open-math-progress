import R5bc
open OMA.S_oeis_a262954
namespace A262954
namespace Covariance
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s P₀ : ℕ} {S T d e : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
open Moments (seen signed rate_pos)
open Straight (w)
variable {C E : Finset (Finset ℕ)} {wt : Finset ℕ → ℝ}
open Progressions (select Fair unit_fair)
open RootMoment (points points_pos bias bias_eq zero_prog count_root)
open Shield (weight weight_nonneg weight_total weight_zero weighted_major)
variable {F : ℕ → ℕ → ℝ}

def joint (U H : ℕ) (d e : Finset ℕ) :=
  avg U (fun n => dev H d n * dev H e n)

theorem joint_swap (U H : ℕ) (d e : Finset ℕ) : joint U H d e = joint U H e d := by
  unfold joint
  exact congrArg (avg U) (funext fun _ => mul_comm ..)

theorem joint_step (hp : p ∈ primes N) (hd : d ⊆ primes N) (he : e ⊆ primes N)
    (ha : p ∉ d) (hb : p ∉ e) (hu : 8*modulus (insert p d)*modulus e ≤ U) (H : ℕ) :
    (p:ℝ)*joint U H (insert p d) e = joint U H d e := by
  let s := 8*modulus d*modulus e
  have hs : 0 < s := by have := mod_pos hd; have := mod_pos he; unfold s; positivity
  have hv : 8*modulus (insert p d)*modulus e = s*p := by rw [modal ha]; unfold s; ring
  have hd' : 8*modulus d ∣ s := dvd_mul_right ..
  have he' : 8*modulus e ∣ s := by unfold s; rw [mul_right_comm]; exact dvd_mul_right ..
  have hc : p.Coprime s := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_mul_iff_right.mpr ⟨coprime_eight hp,coprime hp hd ha⟩,coprime hp he hb⟩
  have ht := dev_per (insert_subset hp hd) H
  have hq := (dev_per he H).up he'
  unfold joint
  apply merge hs (mem_primes.mp hp).1.pos (hv ▸ hu : s*p ≤ U)
  · rw [← hv]
    exact (ht.up (dvd_mul_right ..)).mul (hq.up (hv.symm ▸ dvd_mul_right s p))
  · exact ((dev_per hd H).up hd').mul hq
  intro a
  simp only [hq.step,← sum_mul,dev_drop hd hp ha hd' hc]

theorem joint_diag (hd : d ⊆ primes N) (hu : 8*modulus d ≤ U) (H : ℕ) :
    (modulus d:ℝ)*|joint U H d d| ≤ 2^(d.card) * (2*(H:ℝ)*size U) := by
  have hl (n : ℕ) : |dev H d n * dev H d n| ≤ 2^d.card * |dev H d n| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (dev_bound hd n H) (abs_nonneg _)
  have he := (avg_abs U _).trans (avg_le hl U)
  rw [avg_mul] at he
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (modulus d))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (dev_first hd hu H) (by positivity)

def fee (d e : Finset ℕ) : ℝ :=
  (modulus (d ∩ e):ℝ)*2^(d ∩ e).card / (modulus d * (modulus e:ℝ))

theorem fee_nn (d e : Finset ℕ) : 0 ≤ fee d e := by unfold fee; positivity

theorem fee_swap (d e : Finset ℕ) : fee d e = fee e d := by
  rw [fee,inter_comm,mul_comm (modulus d:ℝ),fee]

theorem joint_left (hd : d ⊆ primes N) (he : e ⊆ primes N)
    (hu : 8*modulus d*modulus e ≤ U) (H : ℕ) :
    (modulus d:ℝ)*joint U H d e = (modulus (d ∩ e):ℝ)*joint U H (d ∩ e) e := by
  induction d using Finset.strongInductionOn with
  | _ d ih =>
    by_cases ht : d ⊆ e
    · rw [inter_eq_left.mpr ht]
    obtain ⟨p,hp,hb⟩ := not_subset.mp ht
    have ha := hd hp
    have hl := erase_ssubset hp
    have hz : p ∉ d.erase p := notMem_erase _ _
    have hd' := (erase_subset p d).trans hd
    have hi : d ∩ e = d.erase p ∩ e := by ext; simp; grind
    have hu' := hu
    nth_rw 1 [← insert_erase hp] at hu'
    have hg := joint_step ha hd' he hz hb hu' H
    rw [insert_erase hp] at hg
    have hh : modulus d = p * modulus (d.erase p) :=
      (congrArg modulus (insert_erase hp)).symm.trans (modal hz)
    rw [hi,hh,Nat.cast_mul,mul_comm (p:ℝ),mul_assoc,hg]
    apply ih _ hl hd'
    apply le_trans _ hu
    have hm : modulus (d.erase p) ≤ modulus d := by
      conv_rhs => rw [hh]
      exact Nat.le_mul_of_pos_left _ (mem_primes.mp ha).1.pos
    gcongr

end
end Covariance


end A262954
