import Twist
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

lemma half_factorial {s : Finset ℕ} {B : ℕ} (hB : 7 ≤ B)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ B) :
    (∑ p ∈ s, log p / p) ≤ (3/2)*log (↑(2*B:ℕ):ℝ) := by
  have hb : (0:ℝ) < ↑(2*B:ℕ) := by positivity
  have hle := (Nat.le_of_dvd (Nat.factorial_pos (2*B))
    (prod_dvd_factorial (2*B) (s := s) (fun p h => (hs p h).1))).trans
      (Nat.factorial_le_pow (2*B))
  have he : (∏ p ∈ s, (p:ℝ)^(2*B/p)) ≤ (↑(2*B:ℕ):ℝ)^(2*B) := by exact_mod_cast hle
  have hpos (p : ℕ) (h : p ∈ s) : 0 < (p:ℝ)^(2*B/p) := by
    have := (hs p h).1.pos
    positivity
  have hh := Real.log_le_log (prod_pos hpos) he
  rw [Real.log_prod (fun p h => (hpos p h).ne'),Real.log_pow] at hh
  apply le_of_mul_le_mul_left _ hb
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, (3/2)*log ((p:ℝ)^(2*B/p)) := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨hp,hpB⟩ := hs p h
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hp0 : (0:ℝ) < p := by linarith
      have hl : 2*(2*B) ≤ 3*(2*B/p)*p := by
        have h1 := Nat.mod_lt (2*B) hp.pos
        have h2 := Nat.div_add_mod (2*B) p
        have h3 : 2 ≤ 2*B/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
        nlinarith
      have hl' : (↑(2*B:ℕ):ℝ) / p ≤ 3/2*(↑(2*B/p:ℕ):ℝ) := by
        rw [div_le_iff₀ hp0]
        have hh : (2:ℝ)*↑(2*B:ℕ) ≤ 3*↑(2*B/p:ℕ)*p := by exact_mod_cast hl
        linarith
      rw [Real.log_pow]
      convert mul_le_mul_of_nonneg_right hl' (Real.log_nonneg hp') using 1 <;> ring
    _ ≤ _ := by rw [←mul_sum];linarith

def sizeW (B : ℕ) (s : Finset ℕ) := log B + ∑ p ∈ s, log p/p

lemma size_bound {B : ℕ} {s : Finset ℕ} (hw : Window B s) :
    log B ≤ sizeW B s ∧ sizeW B s ≤ (13/5)*log B := by
  have hb := hw.1
  have hn (p : ℕ) (hp : p ≤ 5) : p ∉ s := fun h => by have := (hw.2 p h).2.1;omega
  have hx := half_factorial (s:=insert 2 (insert 3 (insert 5 s))) hb (by
    intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · exact ⟨by decide,by omega⟩
    · exact ⟨by decide,by omega⟩
    · exact ⟨by decide,by omega⟩
    · exact ⟨(hw.2 p hp).1,(hw.2 p hp).2.2⟩)
  rw [sum_insert (by simp [hn 2 (by decide)]),sum_insert (by simp [hn 3 (by decide)]),
    sum_insert (hn 5 le_rfl),Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hx
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)
  have hl' := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (by norm_num : (2:ℝ)^2 ≤ 5)
  have hl'' := Real.log_le_log (by norm_num : (0:ℝ) < 2^8)
    (show (2:ℝ)^8 ≤ (B:ℝ)^3 by
      exact_mod_cast (show 2^8 ≤ B^3 from le_trans (by decide) (Nat.pow_le_pow_left hb 3)))
  rw [Real.log_pow] at hl'
  rw [Real.log_pow,Real.log_pow] at hl''
  push_cast at hx hl' hl''
  unfold sizeW
  exact ⟨by have h := (weight_bounds hw).1;unfold weight at h;linarith,by linarith⟩


lemma size_step {B p : ℕ} {s : Finset ℕ} (hw : Window B (insert p s))
    (hs : Window p s) (hne : p ∉ s) :
    sizeW p s * (1+5/(13*(p:ℝ))) ≤ sizeW B (insert p s) := by
  have hp := hs.1
  have hp' : (0:ℝ) < p := by positivity
  have h := Real.log_le_log hp' (show (p:ℝ) ≤ B by
    exact_mod_cast (hw.2 p (mem_insert_self ..)).2.2)
  have he : sizeW p s * (5/(13*(p:ℝ))) ≤ log p/p := by
    field_simp
    linarith [(size_bound hs).2]
  rw [mul_add,mul_one]
  unfold sizeW at *
  rw [sum_insert hne]
  linarith

def rel (W L : ℝ) : ℝ := 4*(44*W/L)^44
lemma rel_nn (W L : ℝ) : 0 ≤ rel W L := by unfold rel;positivity
lemma rel_base {W N : ℝ} (hw : 1 ≤ W) (hn : 1 ≤ N) :
    1 ≤ N * rel W (1+log N) := by
  have hn0 : 0 < N := by linarith
  have hl := log_nonneg hn
  have hl' : 0 < 1 + log N := by linarith
  let t := N^((↑(44:ℕ):ℝ)⁻¹)
  have ht := Real.rpow_inv_natCast_pow hn0.le (by decide : (44:ℕ) ≠ 0)
  have ht' : 0 < t := Real.rpow_pos_of_pos hn0 _
  have hle := Real.log_le_sub_one_of_pos ht'
  have htlog : log t = (1/44)*log N := by unfold t; rw [Real.log_rpow hn0]; norm_num
  rw [htlog] at hle
  have h : 1 ≤ t * (44*W/(1+log N)) := by
    rw [←mul_div_assoc,le_div_iff₀ hl']
    nlinarith
  have h1 := one_le_pow₀ h (n := 44)
  rw [mul_pow,show t^44=N from ht] at h1
  unfold rel
  linarith

lemma rel_shift {w L d : ℝ} (hd : 0 ≤ d) (hL : 44*d < L) :
    rel w (L-d) ≤ 3*rel w L := by
  have hL0 : 0 < L := by linarith
  have hld : 0 < L-d := by linarith
  have h1 := pow_le_pow_left₀ hL0.le (show L ≤ 44/43*(L-d) by linarith) 44
  rw [mul_pow] at h1
  have hh : L^44 ≤ 3*(L-d)^44 := h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  rw [rel,rel,div_pow,div_pow,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*(44*w)^44) using 1 <;> ring

end
end A270706.Grid
