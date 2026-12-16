import ShareSum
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

def pairKey (z : Index × Index) := (largeMod z,overlap z,signedDet z)
def packet (R : Finset (Index × Index)) (J : ℕ × ℕ × ℤ) :=
    R.filter fun z => pairKey z = J

theorem key_eq (h : z∈packet R₀ J₀) :
    largeMod z=J₀.1 ∧ overlap z=J₀.2.1 ∧ signedDet z=J₀.2.2 := by
  have he := (mem_filter.mp h).2
  rw [← he];exact ⟨rfl,rfl,rfl⟩

theorem key_product (h : z∈packet R₀ J₀) : z.1.1*z.2.1=J₀.2.1*J₀.1 := by
  rw [← (key_eq h).1,← (key_eq h).2.1,largeMod,overlap,Nat.gcd_mul_lcm]

theorem front_halves (h : z∈frame n D W G t) : z.1∈fronts D W t ∧ z.2∈fronts D W t :=
  (frame_mem.mp h).1

theorem key_inj (hw : 4*G≤W) (hr : R₀ ⊆ frame n D W G t) (J₀ : ℕ × ℕ × ℤ) :
    Set.InjOn (fun z : Index × Index => z.1.1) (packet R₀ J₀) := by
  rintro ⟨⟨q,b⟩,⟨p,a⟩⟩ hz ⟨⟨r,x⟩,⟨s,y⟩⟩ hy hp
  change q=r at hp
  subst r
  have hf := hr (mem_filter.mp hz).1
  have he := hr (mem_filter.mp hy).1
  obtain ⟨h₁,h₂⟩ := front_halves hf
  obtain ⟨h₃,h₄⟩ := front_halves he
  have hh : p=s := Nat.eq_of_mul_eq_mul_left (q_front h₁)
    ((key_product hz).trans (key_product hy).symm)
  subst s
  have hg : q.gcd p<G := (frame_mem.mp hf).2.1
  have hu : detZ q b p a=detZ q x p y := (key_eq hz).2.2.trans (key_eq hy).2.2.symm
  obtain ⟨rfl,rfl⟩ := detZ_unique (q_front h₁) (q_front h₂)
    (show 4*q.gcd p≤W by omega) (mem_fronts.mp h₁).2 (mem_fronts.mp h₂).2
    (mem_fronts.mp h₃).2 (mem_fronts.mp h₄).2 hu
  rfl

theorem packet_card (hw : 4*G≤W) (hr : R₀ ⊆ frame n D W G t) (J₀ : ℕ × ℕ × ℤ) :
    (packet R₀ J₀).card ≤ J₀.1.divisors.card := by
  apply card_le_card_of_injOn _ _ (key_inj hw hr J₀)
  intro z hz
  obtain ⟨h₁,h₂⟩ := front_halves (hr (mem_filter.mp hz).1)
  rw [← (key_eq hz).1]
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left ..,(Nat.lcm_pos (q_front h₁) (q_front h₂)).ne'⟩

end
end A262954.Window

