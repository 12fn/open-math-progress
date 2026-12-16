import ForceLong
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

theorem meet_reduce {L : ℝ} (hL : 1≤L) (hH : 0<H) (hr : 0<R) (hp : 0<P)
    (hh : H≤2*R*P) (hx : har D ≤ L) (hy : har (2*H^2)≤L) :
    (∑ q ∈ Ioc R D, meet H q/q) ≤ 113*H*L^16*P := by
  have ht : Ioc R D ⊆ Icc 1 D := fun q h =>
    mem_Icc.mpr ⟨by have := (mem_Ioc.mp h).1;omega,(mem_Ioc.mp h).2⟩
  apply (meet_log ht hr (fun q h => (mem_Ioc.mp h).1.le) hL hH hy).trans
  have hl : har D ≤ L^16*P := hx.trans ((le_self_pow₀ hL (by decide : 16≠0)).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hp)))
  have hm : (H:ℝ)≤2*R*P := by exact_mod_cast hh
  have he : 56*(H:ℝ)^2*L^16/R ≤ 112*H*L^16*P := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hm (show 0≤(H:ℝ)*L^16 by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) H)]

theorem energy_scaled (hb : 2≤b) (hr : 0<R) (hp : 0<P)
    (hh : horiz b ≤ 2*R*P) :
    (∑ n ∈ range (2^b), (Arc.part (horiz b) n (Ioc R (endQ b)))^2) ≤
      2^22*(2:ℝ)^b*horiz b*(b+3)^19*P := by
  have hd : endQ b^2 ≤ 2^(b+6) := by
    rw [endQ,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold endB;omega)
  have hx : har (endQ b) ≤ (b:ℝ)+3 := (har_pow (endB b)).trans (by
    exact_mod_cast (by unfold endB;omega : endB b + 1 ≤ b+3))
  have hy : har (2*(horiz b)^2) ≤ (b:ℝ)+3 := by
    apply le_trans _ hx
    apply har_mono
    rw [horiz,← pow_mul,← pow_succ',endQ]
    exact Nat.pow_le_pow_right (by decide) (by unfold endB;omega)
  have hs : 8*2^b ≤ 2^(b+6) := by rw [pow_add];omega
  have hm := meet_reduce (by linarith [Nat.cast_nonneg (α:=ℝ) b] : (1:ℝ)≤b+3)
    (by unfold horiz;positivity) hr hp hh hx hy
  have ht : Ioc R (endQ b) ⊆ Icc 1 (endQ b) := fun q h =>
    mem_Icc.mpr ⟨by have := (mem_Ioc.mp h).1;omega,(mem_Ioc.mp h).2⟩
  apply (Mesh.tail_square le_rfl ht (by positivity) hd hs (horiz b)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ ((b:ℝ)+3)^2 * (64*2^(b+6)*(4*((b:ℝ)+3)*(113*horiz b*((b:ℝ)+3)^16*P))) := by
      have hx' : (0:ℝ)≤(∑ q ∈ Ioc R (endQ b),meet (horiz b) q/q) :=
        sum_nonneg fun q _ => div_nonneg (Mesh.meet_pos ..) (Nat.cast_nonneg _)
      gcongr <;> linarith
    _ = (1851392:ℝ)*2^b*horiz b*(b+3)^19*P := by rw [pow_add];ring
    _ ≤ _ := by gcongr <;> norm_num

end
end A262954.Window
