import Agree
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
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

def joined (q b p a : ℕ) := q.lcm p/q*b + q.lcm p/p*a

def doublePhase (q b p a : ℕ) (z : ℕ × ℕ) :=
  conj (psi q (b*z.1)) * conj (psi p (a*z.2))

theorem psi_inflate (hd : 0<D) (hq : q∣D) (b x : ℕ) :
    psi D ((D/q*b)*x) = psi q (b*(x%q)) := by
  have hp := Nat.pos_of_dvd_of_pos hq hd
  have ht : x%q ≡ x [MOD q] := Nat.mod_mod ..
  rw [psi_eq hp (ht.mul_left b),mul_assoc]
  have hv := psi_cancel (Nat.div_pos (Nat.le_of_dvd hd hq) hp) (d:=q) (b*x)
  rwa [Nat.div_mul_cancel hq] at hv

theorem phase_project (hq : 0<q) (hp : 0<p) (b a x : ℕ) :
    doublePhase q b p a (projectTwo q p x) = conj (psi (q.lcm p) (joined q b p a*x)) := by
  have h := Nat.lcm_pos hq hp
  rw [joined,add_mul,psi_add,psi_inflate h (Nat.dvd_lcm_left ..),
    psi_inflate h (Nat.dvd_lcm_right ..),map_mul]
  rfl

theorem agree_phase (hq : 0<q) (hp : 0<p) (n b a : ℕ) :
    ∑ z ∈ agreeSet n q p, doublePhase q b p a z =
      ∑ x ∈ blocked n (q.lcm p),conj (psi (q.lcm p) (joined q b p a*x)) := by
  rw [← project_image hq hp,sum_image (project_inj ..)]
  exact sum_congr rfl fun x _ => phase_project hq hp b a x

theorem double_avg (n q b p a : ℕ) :
    rootAmp n q b * rootAmp n p a =
    (∑ z ∈ pairsAt n q p, doublePhase q b p a z) / (pairsAt n q p).card := by
  rw [rootAmp,rootAmp,rootAvg,rootAvg,div_mul_div_comm,sum_mul_sum,
    pairsAt,card_product,Nat.cast_mul,sum_product]
  rfl

theorem all_agree (hq : 0<q) (hp : 0<p) (he : agreeSet n q p = pairsAt n q p) (b a : ℕ) :
    rootAmp n q b * rootAmp n p a = rootAmp n (q.lcm p) (joined q b p a) := by
  rw [double_avg,← he,agree_phase hq hp,agree_card hq hp]
  rfl

def remPhase (n q b p a : ℕ) :=
   (∑ z ∈ pairsAt n q p \ agreeSet n q p, doublePhase q b p a z) / (pairsAt n q p).card

def agreeFrac (n q p : ℕ) : ℝ := ((blocked n (q.lcm p)).card:ℝ)/(pairsAt n q p).card

theorem double_split (hq : 0<q) (hp : 0<p) (n b a : ℕ) :
    rootAmp n q b * rootAmp n p a = remPhase n q b p a +
      (agreeFrac n q p:ℂ)*rootAmp n (q.lcm p) (joined q b p a) := by
  have h : agreeSet n q p ⊆ pairsAt n q p := filter_subset ..
  rw [double_avg,← sum_sdiff h,add_div,remPhase,agree_phase hq hp,
     rootAmp,rootAvg,agreeFrac,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  by_cases he : (blocked n (q.lcm p)) = ∅
  · simp [he]
  have hc : ((blocked n (q.lcm p)).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he))
  rw [div_mul_div_comm,mul_comm ((blocked n (q.lcm p)).card : ℂ),mul_div_mul_right _ _ hc]

end
end A262954.Window

