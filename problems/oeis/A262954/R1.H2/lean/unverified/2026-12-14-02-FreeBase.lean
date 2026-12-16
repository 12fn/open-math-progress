import ShellBound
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

open OMA.S_oeis_a262954
theorem free_of_small (hn : OMA.S_oeis_a262954.a n ≤ 1) :
    ∃ m k : ℕ, 8*n+1=k^4*(8*m+1) ∧ FourthFree (8*m+1) ∧ OMA.S_oeis_a262954.a m ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : FourthFree (8*n+1)
    · exact ⟨n,1,by simp,h,hn⟩
    unfold FourthFree at h
    push Not at h
    obtain ⟨k,hk,h⟩ := h
    obtain ⟨ho,d,hd,he⟩ := split_fourth hk h
    have hh : OMA.S_oeis_a262954.a d ≤ 1 := le_of_not_gt (fun hh => hn.not_gt (lift_two ho he hh))
    obtain ⟨m,r,hr,hm,ha⟩ := ih d hd hh
    exact ⟨m,k*r,by rw [he,hr,mul_pow,mul_assoc],hm,ha⟩

def baseBlock (B J : ℕ) := (Ioc (max (2*B) (4*(J-1))) (4*J)).biUnion smallShell

theorem base_scale (h : 2^63≤2*B) (hj : J≤B) (hb : b∈Ioc (max (2*B) (4*(J-1))) (4*J)) :
    (smallShell b).card ≤ 2^(3*J+3)*outerRate (2^2*B) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hb
  have hh := shell_bound (by omega : 2^63≤b)
  apply Nat.le_of_mul_le_mul_left _ (by unfold horiz;positivity : 0<horiz b)
  apply hh.trans
  rw [← mul_assoc,horiz,← pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (outer_mono (by omega))

theorem base_count (h : 2^63≤2*B) (hj : J≤B) :
    (baseBlock B J).card ≤ 4*(2^(3*J+3)*outerRate (2^2*B)) := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun b hb => base_scale h hj hb)).trans
  rw [sum_const,smul_eq_mul,Nat.card_Ioc]
  exact Nat.mul_le_mul_right _ (by omega)

def outValue (z : ℕ × ℕ) := (z.2^4*(8*z.1+1))/8
def fullBlock (B J : ℕ) :=
  ((baseBlock B J) ×ˢ range (2^(B-J+1))).image outValue
def shortBlock (B : ℕ) :=
  (range (2^(2*B)) ×ˢ range (2^B)).image outValue

theorem short_block_count (B : ℕ) : (shortBlock B).card ≤ 2^(3*B) := by
  apply card_image_le.trans
  rw [card_product,card_range,card_range,← pow_add,show 2*B+B=3*B by omega]

theorem full_count (h : 2^63≤2*B) (hj : J≤B) :
    (fullBlock B J).card ≤ 64*outerRate (2^2*B)*2^B*4^J := by
  apply card_image_le.trans
  rw [card_product,card_range]
  apply (Nat.mul_le_mul_right _ (base_count h hj)).trans
  rw [show (4:ℕ)=2^2 by decide,show (64:ℕ)=2^6 by decide,← pow_mul]
  have he : 2^(3*J+3)*2^(B-J+1) = 2^4*2^B*2^(2*J) := by
    simp only [← pow_add]
    congr 1
    omega
  rw [show 2^2*(2^(3*J+3)*outerRate (2^2*B))*2^(B-J+1) =
    2^2*outerRate (2^2*B)*(2^(3*J+3)*2^(B-J+1)) by ring,he]
  exact le_of_eq (by ring)

end
end A262954.Window
