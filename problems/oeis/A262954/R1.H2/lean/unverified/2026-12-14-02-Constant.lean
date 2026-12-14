import SmallProd
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

def length (B : ℕ) := Nat.log 2 B + 1
def aux (B : ℕ) := 32*length B
def size (L : ℕ) := (L^3).sqrt+1
def E (B : ℕ) := 2^1200*size (length B)

theorem size_lower (hL : 0<L) : 3*Real.log L ≤ 2*Real.log (size L) := by
  have hs : 0<size L := Nat.succ_pos _
  have ht : (L:ℝ)^3 ≤ (size L:ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' (L^3)).le
  have h := Real.log_le_log (by positivity) ht
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at h
  exact h

theorem small_value (hL : 0<L) (f : ℕ → ℕ) (n : ℕ) :
    (1:ℚ) ≤ (2^1195*size L:ℕ)*mass (primitiveWeight n) (allP (2^(32*L))) f := by
  let Y := 2^(32*L)
  have hy : 2 ≤ Y := Nat.le_self_pow (by positivity) _
  have h₁ : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hy)
  have h₂ : Real.log Y ≤ (32:ℝ)*L := by
    unfold Y
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    apply mul_le_of_le_one_right (by positivity)
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₃ := Real.log_le_log h₁ h₂
  rw [Real.log_mul (by norm_num) (by positivity)] at h₃
  let M := mass (primitiveWeight n) (allP Y) f
  have hm : 0 < (M:ℝ) := Rat.cast_pos.mpr (mass_pos (fun _ h => (mem_allP.mp h).1) f (primitiveWeight n))
  have hs : 0<size L := Nat.succ_pos _
  have ht : (1:ℝ) ≤ 2^1195*(size L:ℝ)*M := by
    rw [← Real.log_le_log_iff (by norm_num) (by positivity),Real.log_one,
      Real.log_mul (by positivity) hm.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Nat.cast_ofNat]
    unfold M
    linarith only [Real.log_two_gt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32),
      h₃,size_lower hL,small_prod hy f n]
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact ht

theorem full_value (hn : n < 2^b) (hB : B=b+3) (hi : 8 ≤ aux B)
    (hp : 32+16*B ≤ 2^aux B) (hj : aux B ≤ j)
    (hs : |drift (slice (aux B) j) n| ≤ 1) :
    (1:ℚ) ≤ (E B:ℚ)/2 * mass (primitiveWeight n) (allP (2^j)) (fun p => Nat.log p (2^j)) := by
  let f (p : ℕ) := Nat.log p (2^j)
  have hf (p) (h : p ∈ slice (aux B) j) : 1 ≤ f p := by
    obtain ⟨ht,_,hd⟩ := in_slice.mp h
    exact Nat.le_log_of_pow_le ht.one_lt (by rwa [pow_one])
  have hl : 0 < length B := Nat.succ_pos _
  have h := small_value hl f n
  have ht := product_floor hn hi (by rw [← hB];exact hp) hs f hf
  have hd : allP (2^aux B) ⊆ allP (2^j) := by
    intro p hh
    obtain ⟨h₁,h₂⟩ := mem_allP.mp hh
    exact mem_allP.mpr ⟨h₁,h₂.trans (Nat.pow_le_pow_right (by decide) hj)⟩
  have he : mass (primitiveWeight n) (slice (aux B) j) f *
      mass (primitiveWeight n) (allP (2^aux B)) f =
      mass (primitiveWeight n) (allP (2^j)) f := prod_sdiff hd
  change _ ≤ _ * mass (primitiveWeight n) (allP (2^j)) f
  rw [← he]
  apply (one_le_mul_of_one_le_of_one_le ht h).trans_eq
  unfold E aux
  push_cast
  rw [show (1200:ℕ)=1195+5 by decide,pow_add];ring
end
end A262954.Typical
