import RotateSum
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

theorem first_marginal (hw : shallow n D) (hd : p≤D) (ho : p%2=1) (q : ℕ)
    (f : ℕ → ℂ) :
    ∑ z ∈ agreeSet n q p, f z.1 =
    (∑ x ∈ blocked n q, f x) * (((blocked n p).card:ℂ) / (blocked n (q.gcd p)).card) := by
  rw [agreeSet,pairsAt,sum_filter,sum_product,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← matches_lift hw hd ho (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..) hx,mul_sum]
  simp [matchesAt]

theorem agree_card_mul (hw : shallow n D) (hd : p≤D) (ho : p%2=1) (q : ℕ) :
    ((agreeSet n q p).card:ℂ) = (blocked n q).card *
      (((blocked n p).card:ℂ) / (blocked n (q.gcd p)).card) := by
  simpa using first_marginal hw hd ho q (fun _ => 1)

theorem agree_ne (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hy : y∈blocked n p) (hx : x∈blocked n q) : ((agreeSet n q p).card:ℂ) ≠ 0 := by
  have hg := reduce_root (Nat.gcd_dvd_right q p) (Nat.gcd_pos_of_pos_right _ (by omega)) hy
  rw [agree_card_mul hw hd ho]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨x,hx⟩))
    (div_ne_zero (Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨y,hy⟩))
      (Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨_,hg⟩)))

theorem first_weight (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hx : x∈blocked n q) (b : ℕ) :
    ∑ z ∈ agreeSet n q p, conj (psi q (b*z.1)) =
      (agreeSet n q p).card * rootAmp n q b := by
  have hc : ((blocked n q).card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨x,hx⟩)
  rw [first_marginal hw hd ho q (fun x => conj (psi q (b*x))),agree_card_mul hw hd ho,
    rootAmp,rootAvg,mul_comm ((blocked n q).card:ℂ),mul_assoc,mul_div_cancel₀ _ hc,mul_comm]

theorem rotate_phase_sum (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hs : Squarefree (p.gcd (8*n+1))) (hx : x∈blocked n q) (a b : ℕ) :
    ∑ r ∈ orbit n p, ∑ z ∈ agreeSet n q p, doublePhase q b p (a*r) z =
    (agreeSet n q p).card * rootAmp n q b * ((orbit n p).card * rootAmp n p a) := by
  rw [sum_comm,← first_weight hw hd ho hx,sum_mul]
  apply sum_congr rfl
  intro z hz
  have hy := (mem_product.mp (mem_filter.mp hz).1).2
  rw [← orbit_sum hw hd ho hs hy,mul_sum]
  rfl

end
end A262954.Window

