import CountLow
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

set_option exponentiation.threshold 4096 in
theorem calculate (B w : ℕ) :
    2^22*((2^3)*B)^10*(16*(2^60*w^14*((2^3)*B)^4)*(2^1024*w^2))*(2^1024*w^2)^2 =
    2^3200*B^14*w^20 := by
  ring

set_option exponentiation.threshold 4096 in
theorem explicit_coeff (hb : 1≤B) :
    1+128*outerRate (4*B) ≤ 2^3208*B^14*(Nat.log 2 (4*B)+1)^20 := by
  let w := Nat.log 2 (4*B)+1
  have ht : 2^w ≤ 2^3*B := by
    rw [show w=Nat.log 2 (4*B)+1 from rfl,pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : 4*B≠0)
    omega
  have hc : tailRate (4*B) w ≤ 2^3200*B^14*w^20 := by
    rw [← calculate,tailRate,spend,costU,invU]
    have h : 4*B+3≤2^3*B := by omega
    gcongr
  have hw : 0<w := Nat.succ_pos _
  have hp : 129≤2^3200*B^14*w^20 := by
    exact Nat.le_trans (by decide : 129 ≤ 2^8) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 8≤3200))
      ((Nat.le_mul_of_pos_right _ (show 0<B^14 from Nat.pow_pos hb)).trans
        (Nat.le_mul_of_pos_right _ (show 0<w^20 from Nat.pow_pos hw))))
  change 1+128*(1+tailRate (4*B) w) ≤ 2^3208*B^14*w^20
  rw [show (3208:ℕ)=8+3200 by decide,pow_add,mul_assoc (2^8),mul_assoc (2^8)]
  omega

def fewThrough (X : ℕ) := {n ∈ range (X+1) | OMA.S_oeis_a262954.a n≤1}

theorem few_subset (hx : X<2^b) (hl : b+3≤4*B) : fewThrough X ⊆ atMostOne B := by
  intro n hn
  obtain ⟨hn,ha⟩ := mem_filter.mp hn
  have := mem_range.mp hn
  rw [atMostOne_mem]
  refine ⟨lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) hl),ha⟩
  rw [pow_add];omega

theorem few_explicit (hb : 2^64≤b) (hx : X<2^b) :
    (fewThrough X).card ≤ 2^(3213+3*b/4)*b^14*(Nat.log 2 b+2)^20 := by
  let B := (b+6)/4
  have hl : b+3≤4*B := by unfold B;omega
  have hh : 4*B≤b+6 := by unfold B;omega
  have hw : Nat.log 2 (4*B)+1 ≤ Nat.log 2 b+2 := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1<2) b
    have ht' : 4*B < 2^(Nat.log 2 b+1+1) := by rw [pow_succ];omega
    have hs := (Nat.log_lt_iff_lt_pow (by decide : 1<2) (by omega : 4*B≠0)).mpr ht'
    omega
  apply ((card_le_card (few_subset hx hl)).trans (all_small (by omega))).trans
  apply (Nat.mul_le_mul_left _ (explicit_coeff (by omega : 1≤B))).trans
  rw [← mul_assoc,← mul_assoc,← pow_add]
  have hs : 3*B+3208 ≤ 3213+3*b/4 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs)
    (Nat.pow_le_pow_left (by omega) 14)) (Nat.pow_le_pow_left hw 20)

end
end A262954.Window
