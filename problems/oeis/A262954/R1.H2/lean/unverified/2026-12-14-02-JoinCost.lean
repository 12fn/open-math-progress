import PairKey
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
variable {z z' : Index × Index}
variable {J₀ : ℕ × ℕ × ℤ} {R₀ : Finset (Index × Index)}

def factorPair (n D : ℕ) (z : Index × Index) :=
    cyl n D z.1.1 0 1*cyl n D z.2.1 0 1

def sharePair (n : ℕ) (z : Index × Index) (j : ℕ) :=
    shareAt n z.1.1 z.1.2 z.2.1 z.2.2 j

def shiftedRe (n : ℕ) (J : ℕ × ℕ × ℤ) (j : ℕ) :=
    (zAmp n J.1 (J.2.2+↑(j*(J.1/J.2.1):ℕ))).re

theorem cross_join (hs : shallow n D) (hz : z∈frame n D W G t) :
    crossTerm n D z = factorPair n D z *
      (jointAmp n z.1.1 z.1.2 z.2.1 z.2.2).re := by
  obtain ⟨⟨h₁,h₂⟩,_,ha,hb⟩ := frame_mem.mp hz
  obtain ⟨_,hl,ho⟩ := odd_mem.mp (mem_fronts.mp h₂).1
  have he := mem_red.mp (b_front h₂)
  rw [← shared_avg hs hl ho (q_front h₁) he.1.le he.2 ha hb]
  rw [crossTerm,atom,atom,map_mul,Complex.conj_ofReal,mul_mul_mul_comm,
    ← Complex.ofReal_mul,Complex.re_ofReal_mul,factorPair]

theorem cross_key (hs : shallow n D) (hr : R₀ ⊆ frame n D W G t)
    (hz : z∈packet R₀ J₀) :
    crossTerm n D z =
      ∑ j∈range J₀.2.1, (factorPair n D z*sharePair n z j) * shiftedRe n J₀ j := by
  have h := hr (mem_filter.mp hz).1
  obtain ⟨h₁,h₂⟩ := front_halves h
  have hq := q_front h₁
  have hp := q_front h₂
  have ha := (mem_red.mp (b_front h₂)).1.le
  rw [← (mem_filter.mp hz).2,cross_join hs h,joint_real hq hp ha,mul_sum]
  have he : largeMod z/overlap z = spacing z.1.1 z.2.1 := by
    rw [largeMod,overlap,← spacing_mul hq hp,Nat.mul_div_cancel_left _
      (Nat.gcd_pos_of_pos_left _ hq)]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]
  simp only [shiftedRe,pairKey,he]
  rfl

def coeffKey (n D : ℕ) (R : Finset (Index × Index)) (J : ℕ × ℕ × ℤ) (j : ℕ) :=
  ∑ z∈packet R J, factorPair n D z*sharePair n z j

def signedKey (n D : ℕ) (R : Finset (Index × Index)) (J : ℕ × ℕ × ℤ) :=
  ∑ j∈range J.2.1, coeffKey n D R J j * shiftedRe n J j

theorem packet_eq (hs : shallow n D) (hr : R₀ ⊆ frame n D W G t) (J₀ : ℕ × ℕ × ℤ) :
    (∑ z∈packet R₀ J₀,crossTerm n D z) = signedKey n D R₀ J₀ := by
  rw [sum_congr rfl (fun z hz => cross_key hs hr hz),sum_comm,signedKey]
  exact sum_congr rfl fun j _ => (sum_mul ..).symm

theorem by_keys (hs : shallow n D) (hr : R₀ ⊆ frame n D W G t) :
    (∑ z∈R₀,crossTerm n D z) = ∑ J∈R₀.image pairKey,signedKey n D R₀ J := by
  have h (z) (hz : z∈R₀) : pairKey z∈R₀.image pairKey := mem_image_of_mem _ hz
  rw [← sum_fiberwise_of_maps_to h]
  exact sum_congr rfl fun J _ => packet_eq hs hr J

end
end A262954.Window

