import R6cg
open OMA.S_oeis_a262954
namespace A262954
namespace Spectrum
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (branch interval)
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

theorem full_est (hs : suitable Z m S) (ht : S ⊆ roughSet Z X)
    (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hx : X ≤ Z^K) (hr : r < m)
    (hn : (2*H)^4 ≤ n) (hw : 0 < W) (hb : A+q*W = len m H r)
    (hh : 0 ≤ w) (hv : ∀ z ∈ bins S W, ‖partialSum S W c n m r (freq z)‖ ≤ w) :
    |(↑(∑ d ∈ S, Joint.term c n H m r d):ℝ)| ≤
      (q:ℝ)*W*(2*cap K) + (len m H r)*(w*(32*((len m H r:ℝ)/W)+1)) +
        X*cap K * (A*(1/2:ℝ)^q) := by
  have he := smear_error hw (fun i hi => play_bound hs ht hg hk hx hr hn hi c)
    (by omega : 0+A+q*W ≤ len m H r)
  rw [show len m H r-A = q*W by omega,Nat.cast_mul] at he
  have hl := low_le hs hw hb.le hh hv
  have ht' := high hs ht hg hk hx hw c r A q
  have h₁ := (norm_le_norm_sub_add _ (smear W A q (play nonzero S c n m r) 0)).trans
    (add_le_add he le_rfl)
  rw [total hs hr] at h₁
  have h₂ : play nonzero S c n m r =
      fun i => play (fun d => LowFreq.band d W) S c n m r i + play (highBand W) S c n m r i :=
    funext (add S W c n m r)
  rw [h₂,smear_add] at h₁
  have ht₂ := (norm_add_le ..).trans (add_le_add hl ht')
  have he' := h₁.trans (add_le_add le_rfl ht₂)
  rw [← add_assoc] at he'
  simpa only [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs] using he'

def bits (n : ℕ) := Nat.log 2 (8*n+1)+1
def wide (B : ℕ) := 100 ≤ B ∧ (B^247:ℕ) ≤ 2^B
def mesh (B L : ℕ) := L/B^246

theorem mesh_spec (hb : wide B) (hl : B^246 ≤ L) :
    0 < mesh B L ∧ 3*B*mesh B L ≤ L ∧ L ≤ 2*mesh B L*B^246 := by
  have hp := hb.1
  have ht : 0 < B := by omega
  have hw : 0 < mesh B L := Nat.div_pos hl (by positivity)
  have he : mesh B L * B^246 ≤ L := Nat.div_mul_le_self .. 
  have hh : 3*B ≤ B^246 :=
    (Nat.mul_le_mul_right B (by omega : 3 ≤ B)).trans (by
      rw [← sq]; exact Nat.pow_le_pow_right ht (by decide))
  have hv := Nat.lt_mul_div_succ L (pow_pos ht 246)
  refine ⟨hw,by rw [mul_comm];exact le_trans (Nat.mul_le_mul_left _ hh) he,?_⟩
  rw [mul_comm _ (B^246)]
  exact le_trans hv.le (Nat.mul_le_mul_left _ (show mesh B L+1 ≤ 2*mesh B L by omega))

end
end Spectrum
namespace Spectrum
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (branch interval)
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

set_option exponentiation.threshold 510
theorem edge_cost {C : ℝ} (hb : 100 ≤ t) (hc : C ≤ t) (hw : 0 ≤ w) (hl : w*t^246 ≤ u) :
    (3*t)*w*(2*C) ≤ u/(16*t^241) := by
  have hp : 0 < t := by linarith
  have ht : 96*t^243 ≤ t^246 := by
    have hv : 96 ≤ t^3 := le_trans (by linarith : 96 ≤ t)
      (le_self_pow₀ (by linarith) (by decide))
    rw [show 246=3+243 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right hv (by positivity)
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ hl
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hw)
  have he := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 96*w*t^242)
  linarith only [he]

theorem center_cost (hb : 100 ≤ t) (hw : 0 < w) (hl : u ≤ 2*w*t^246) :
    1/t^500*(32*(u/w)+1) ≤ 1/(16*t^241) := by
  have hp : 0 < t := by linarith
  have he : u/w ≤ 2*t^246 := (div_le_iff₀ hw).mpr (by linarith only [hl])
  have h₁ : 1 ≤ t^246 := one_le_pow₀ (by linarith)
  have h₂ : 1040 ≤ t^13 := le_trans (by nlinarith : 1040 ≤ t^2)
    (pow_le_pow_right₀ (by linarith) (by decide))
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 32*(u/w)+1 ≤ 65*t^246 by linarith only [he,h₁]) (by positivity))
  exact (show 65*t^246*(16*t^241) = 1040*t^487 by ring).le.trans
    ((mul_le_mul_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ t^487)).trans_eq
      (by rw [← pow_add]))

theorem far_cost (hb : wide B) (hc : cap K ≤ B) (hx : X ≤ 2^B) (ha : A ≤ L) :
    (X:ℝ)*cap K * (A*(1/2:ℝ)^(3*B)) ≤ L/(16*(B:ℝ)^241) := by
  have hp := hb.1
  have h₀ : 0 < B := by omega
  have ht : 16*(B:ℝ)^242 ≤ (2:ℝ)^B := by
    have h₁ : 16 ≤ (B:ℝ)^5 := by
      exact le_trans (by exact_mod_cast (by omega : 16 ≤ B))
        (le_self_pow₀ (by exact_mod_cast h₀) (by decide))
    apply le_trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
    rw [← pow_add]
    exact_mod_cast hb.2
  rw [one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 1 ≤ (2:ℝ)^B := one_le_pow₀ (by norm_num)
  have he : (X:ℝ)*cap K*A ≤ (2:ℝ)^B*B*L := by exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul hx hc) ha
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
  rw [mul_comm 3 B,pow_mul]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ L*2^B),
    mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ L*((2:ℝ)^B)^2)]

end
end Spectrum

end A262954
