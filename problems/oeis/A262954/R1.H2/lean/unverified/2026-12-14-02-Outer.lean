import Medium
namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

open Local Sift Moment
open Loss (ample starter smallCount repeat_bound)
open Shield (completed)
variable {J K N b w R : ℕ}

theorem meet_scaled {H L R z : ℝ} (hl : 1 ≤ L) (hh : 0 < H) (hr : 0 < R)
    (hc : H ≤ 2*R*L^128) (hz : z ≤ H*L+56*H^2*L^16/R) :
    z ≤ 113*H*L^144 := by
  have ht : H*L ≤ H*L^144 := mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide)) hh.le
  have ht' : 56*H^2*L^16/R ≤ 112*H*L^144 := by
    rw [div_le_iff₀ hr]
    apply le_trans (b:=56*H*L^16*(2*R*L^128))
    · rw [show 56*H^2*L^16=56*H*L^16*H by ring]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    exact le_of_eq (by ring)
  linarith

theorem outer_alg {H L N z t b : ℝ} (hl : 2 ≤ L) (hb : 0 ≤ b) (hb' : b+3 ≤ L)
    (hh : 0 < H) (hn : 0 ≤ N) (hz : z ≤ 113*H*L^144)
    (he : t*(H/L^128)^2 ≤ b^2*(64*(16*N)*(4*(b+3)*z))) :
    H*t ≤ N*L^422 := by
  have hl₀ : 0 < L := by linarith
  have hl₁ : b ≤ L := by linarith
  have hu : b^2*(64*(16*N)*(4*(b+3)*z)) ≤
      L^2*(64*(16*N)*(4*L*(113*H*L^144))) := by
    apply le_trans (b:=b^2*(64*(16*N)*(4*(b+3)*(113*H*L^144))))
    · gcongr
    gcongr
  have h : (64:ℝ)*16*4*113 ≤ L^19 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) hl 19)
    norm_num
  apply le_of_mul_le_mul_right _ hh
  calc
    _ = t*(H/L^128)^2*L^256 := by field_simp
    _ ≤ L^2*(64*(16*N)*(4*L*(113*H*L^144)))*L^256 :=
      mul_le_mul_of_nonneg_right (he.trans hu) (by positivity)
    _ = N*L^403*H*(64*16*4*113) := by ring
    _ ≤ N*L^403*H*L^19 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem outer {L : ℕ} {S W : Finset ℕ} (hn : 0<N) (hh : 0<H) (hn' : N ≤ 2^b)
    (hb : b+3 ≤ L) (hh' : 2*H^2 ≤ 2^b) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2))
    (hr : 0 < R) (hc : H ≤ 2*R*L^128)
    (hs : S ⊆ Icc 1 D) (hs' : ∀ q ∈ S, R ≤ q)
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/L^128 ≤ |Arc.part H n S|) :
    H*W.card ≤ N*L^422 := by
  have he : (W.card:ℝ)*((H:ℝ)/L^128)^2 ≤ ∑ n ∈ range N, (Arc.part H n S)^2 := by
    have h := sum_le_sum (s:=W) fun n h => pow_le_pow_left₀ (by positivity) (hf n h) 2
    simp only [sum_const,nsmul_eq_mul,sq_abs] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => sq_nonneg _))
  have hd₁ := Mesh.tail_square hn' hs (by positivity : 0 < 16*N) hd (by omega) H
  have ha := meet_log hs hr hs' (by exact_mod_cast (show 1 ≤ L by omega) : (1:ℝ) ≤ L) hh
    ((Mesh.har_mono hh').trans ((Mesh.har_pow b).trans (by exact_mod_cast (show b+1 ≤ L by omega))))
  have hD : Mesh.har D ≤ (L:ℝ) := (Mesh.har_mono hd').trans
    ((Mesh.har_pow _).trans (by push_cast; exact_mod_cast (show b+2+1 ≤ L by omega)))
  have h₁ := meet_scaled (show (1:ℝ) ≤ L by exact_mod_cast (by omega : 1 ≤ L))
    (by positivity : (0:ℝ) < H) (by positivity : (0:ℝ) < R) (by exact_mod_cast hc)
    (ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (H:ℝ))) _))
  have h₂ := he.trans hd₁
  push_cast at h₂
  have h := outer_alg (show (2:ℝ) ≤ L by exact_mod_cast (by omega : 2 ≤ L))
    (by positivity : (0:ℝ) ≤ b) (by exact_mod_cast hb) (by positivity)
    (by positivity : (0:ℝ) ≤ N) h₁ h₂
  exact_mod_cast h

end
end A262954.LogBound
