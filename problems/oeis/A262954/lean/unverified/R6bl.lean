import R6bk
open OMA.S_oeis_a262954
namespace A262954
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

def top (n p : ℕ) := (8*n+1)/p^2

theorem Factor.interval (f : Factor n Z p) (hn : 500000 ≤ unit (8*n+1)) :
    root n ≤ top n p ∧ top n p ≤ 8*n+1 ∧
      Real.log (top n p) ≤ 8002*unit (8*n+1) := by
  have hp := f.prime.pos
  have hr : 0 < root n := Nat.le_sqrt.mpr (by omega)
  have hu : Real.log (root n) ≤ Real.log (4*root n:ℕ) := Real.log_le_log
    (by positivity) (by exact_mod_cast (show root n ≤ 4*root n by omega))
  have hh : root n ≤ top n p := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have he : (root n:ℝ)*p^2 ≤ ↑(8*n+1:ℕ) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity),Real.log_pow,Nat.cast_ofNat]
      have hv := (log_root n).2
      have h := f.hi
      unfold unit at *
      linarith only [hu,h,hv,hn]
    exact_mod_cast he
  refine ⟨hh,Nat.div_le_self ..,?_⟩
  have : 0 < top n p := hr.trans_le hh
  have hv : (top n p:ℝ)*p^2 ≤ ↑(8*n+1:ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (8*n+1) (p^2)
  have he := Real.log_le_log (by positivity) hv
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at he
  have hf := f.lo
  unfold unit at *
  linarith only [he,hf]

def zone (z t : ℝ) := 3010*z ≤ t ∧ t ≤ 4990*z

theorem chooseR (g : Setup n Z Y K L) (ha : zone (unit (8*n+1)) t)
    (hv : 0 ≤ v) (hv' : v ≤ Real.log Z / 4) :
    ∃ R : ℕ, 0 < R ∧ 2*R ≤ root n ∧ 3010*unit (8*n+1) ≤ Real.log R ∧
      ∀ X : ℕ, R ≤ X → X ≤ 2*R → t+v ≤ Real.log X ∧ Real.log X ≤ t + Real.log Z := by
  have hz := g.log
  have hm' := g.logs
  have hh := g.min
  have h₀ : 0 < root n := Nat.le_sqrt.mpr (by omega)
  obtain ⟨ht,ht'⟩ := ha
  let R := ⌈Real.exp (t+v)⌉₊
  have hv₀ : 0 ≤ t+v := by linarith
  have hr : 0 < R := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hr' : 0 < (R:ℝ) := by positivity
  have he : t+v ≤ Real.log R := (Real.le_log_iff_exp_le hr').mpr (Nat.le_ceil _)
  have hg : (R:ℝ) ≤ 2*Real.exp (t+v) := by
    have h : (R:ℝ) < Real.exp (t+v)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,Real.one_le_exp hv₀]
  have hx : Real.log (2*R:ℕ) ≤ t+v+4 := by
    have hp := Real.log_le_log (by positivity : (0:ℝ) < ↑(2*R:ℕ))
      (show ((2*R:ℕ):ℝ) ≤ 4*Real.exp (t+v) by push_cast;linarith only [hg])
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hp
    linarith only [hp,Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  have hl : 2*R ≤ root n := by
    have h := (Real.log_le_log_iff (by positivity : (0:ℝ)<↑(2*R:ℕ))
      (by positivity : (0:ℝ)<root n)).mp (by linarith only [hx,hv',ht',hm',hh,(log_root n).1])
    exact_mod_cast h
  refine ⟨R,hr,hl,by linarith,?_⟩
  intro X hl' hu'
  exact ⟨he.trans (Real.log_le_log hr' (by exact_mod_cast hl')),
    (Real.log_le_log (by exact_mod_cast hr.trans_le hl') (by exact_mod_cast hu' :
      (X:ℝ) ≤ ↑(2*R:ℕ))).trans (by linarith)⟩

end
end Divide
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

theorem right_small (hm : 0 < M) (hr : 0 < R)
    (ha : 2*R ≤ M) (ht : 3010*unit (8*n+1) ≤ Real.log R)
    (hh : Real.log M ≤ 8002*unit (8*n+1)) (hn : 500000 ≤ unit (8*n+1)) (hi : i < A) :
    0 < rightEnd M R A i ∧ rightEnd M R A i ≤ root n := by
  have hp : 0 < A := by omega
  have h₁ : 1 ≤ rightEnd M R A i := by
    rw [Bands.rightEnd_iff hm hr hp,mul_one]
    exact (Nat.mul_lt_mul_of_pos_right (show A+i < A*2 by omega) hr).trans_le
      (by rw [mul_assoc,mul_comm M]; exact Nat.mul_le_mul_left _ ha)
  have hu := (Bands.rightEnd_iff hm hr hp).mp (le_refl (rightEnd M R A i))
  have h₂ : R*(rightEnd M R A i) < M := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    rw [← mul_assoc,mul_comm A M]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))) hu
  have h₃ := Real.log_le_log (by exact_mod_cast Nat.mul_pos hr h₁ : (0:ℝ) < ↑(R*rightEnd M R A i:ℕ))
    (by exact_mod_cast h₂.le : ((R*rightEnd M R A i:ℕ):ℝ) ≤ M)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h₃
  have hv : 0 < root n := Nat.le_sqrt.mpr (by omega)
  have he := (Real.log_le_log_iff (by positivity : (0:ℝ)<rightEnd M R A i)
    (by positivity : (0:ℝ)<root n)).mp (by linarith only [ht,hh,h₃,hn,(log_root n).1])
  exact ⟨h₁,by exact_mod_cast he⟩

theorem conditioned (g : Setup n Z Y K L) (f : Factor n Z p)
    (ht : Active n Z Y K L t) (hk : 1 ≤ k) (hl : k ≤ L) (ha : zone (unit (8*n+1)) (k*t)) :
    ∃ R, Test 1 n Z R (top n p) (gain K L / 2) := by
  have hw := width_pos g.fine.1 g.posL
  have hp := active_pos g ht
  obtain ⟨R,hr,hf,hl₁,hx⟩ := chooseR g ha (by positivity) (g.short hl)
  obtain ⟨hd,_,he⟩ := f.interval g.min
  refine ⟨R,hr,?_⟩
  intro A i hi
  obtain ⟨h₁,h₂⟩ := left_box hr hi
  obtain ⟨h₃,h₄⟩ := right_small (hr.trans_le (by omega)) hr (hf.trans hd) hl₁ he g.min hi
  have h₀ : root n ≤ 4*root n := by omega
  have h₅ := h₂.trans (hf.trans h₀)
  have h₆ := h₄.trans h₀
  refine ⟨hr.trans_le h₁,h₅,h₃,h₆,?_⟩
  obtain ⟨hu,hu'⟩ := hx _ h₁ h₂
  rw [← mul_add] at hu
  have hv := (le_mul_of_one_le_left (add_pos hp hw).le (by exact_mod_cast hk : (1:ℝ) ≤ k)).trans hu
  obtain ⟨B,hb,hs,hm⟩ := active_bin g ht hv (hr.trans_le h₁)
  have hz := (MainWeight.root_bound g.small).trans g.big
  have hh := gain_bound g.posK g.fine (hr.trans_le h₁) g.big (h₅.trans hz) g.posL hl hb hs hp.le hm g.cells hu hu'
  linarith only [hh,g.power,pos_one g.posK g.fine h₃ g.big (h₆.trans hz)]

end
end Divide

end A262954
