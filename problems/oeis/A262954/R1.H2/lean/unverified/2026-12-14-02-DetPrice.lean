import PriceRow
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
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}

def frontPairs (D W : ℕ) (t : ℝ) := fronts D W t ×ˢ fronts D W t

def weightOf (n D : ℕ) (z : Index × Index) := gram n D z.1 z.2

def singleFee (n D W : ℕ) (u : ℝ) := 4*logPrice n D^2*u^7*har D^2 / W

def halfMass (n D W : ℕ) (t : ℝ) (h₀ : ℤ) :=
  ∑ z∈frontPairs D W t with z.1.1≤z.2.1 ∧ detAt z.1 z.2=h₀, weightOf n D z

theorem half_price (hs : shallow n D) (ht : TauCap n D u) (hw : 0<W) (t : ℝ) (h₀ : ℤ) :
    halfMass n D W t h₀ ≤ singleFee n D W u := by
  have hl := logPrice_nn n D
  have hu := ht.nn
  have hh := har_nn D
  rw [halfMass,sum_filter,frontPairs,sum_product]
  let A := logPrice n D*u^3
  let B := logPrice n D*u^4*har D
  have ha : 0≤A := by unfold A;positivity
  have hb : 0≤B := by unfold B;positivity
  apply le_trans (b:=A*B*(∑ z∈fronts D W t,(1/(z.1:ℝ))*(1/(z.1:ℝ))))
  · rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    simp only [weightOf,gram,← sum_filter,← mul_sum]
    apply (mul_le_mul (front_price hs ht hz) (row_price hs ht hz h₀)
      (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by unfold A B;ring)
  apply (mul_le_mul_of_nonneg_left (fronts_har hw D t) (mul_nonneg ha hb)).trans
  exact le_of_eq (by unfold A B singleFee;ring)

def detFee (n D W : ℕ) (t : ℝ) (h₀ : ℤ) :=
    ∑ z∈frontPairs D W t with detAt z.1 z.2=h₀, weightOf n D z

theorem full_price (hs : shallow n D) (ht : TauCap n D u) (hw : 0<W) (t : ℝ) (h₀ : ℤ) :
    detFee n D W t h₀ ≤ 2*singleFee n D W u := by
  rw [two_mul]
  apply le_trans _ (add_le_add (half_price hs ht hw t h₀) (half_price hs ht hw t (-h₀)))
  simp only [detFee,halfMass,frontPairs,sum_filter,sum_product]
  conv_rhs => rhs;rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  have he : detAt v z = -detAt z v := det_swap ..
  have hh : weightOf n D (v,z)=gram n D z v := mul_comm .. 
  simp only [he,neg_inj,hh]
  change (if detAt z v=h₀ then gram n D z v else 0) ≤
    (if z.1≤v.1 ∧ detAt z v=h₀ then gram n D z v else 0) +
    (if v.1≤z.1 ∧ detAt z v=h₀ then gram n D z v else 0)
  have := gram_nn n D z v
  split_ifs <;> first | linarith | omega | grind

theorem chosen_price (hs : shallow n D) (ht : TauCap n D u) (hw : 0<W) (t : ℝ)
    (F : Finset ℤ) :
    (∑ z∈frontPairs D W t with detAt z.1 z.2∈F, weightOf n D z) ≤
      F.card*(2*singleFee n D W u) := by
  have hh := sum_le_sum (s:=F) fun h₀ _ => full_price hs ht hw t h₀
  unfold detFee at hh
  rwa [sum_const,nsmul_eq_mul,sum_fiberwise_eq_sum_filter] at hh

end
end A262954.Window

