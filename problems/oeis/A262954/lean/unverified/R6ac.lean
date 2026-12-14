import R6ab
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}

def width (Z L : ℕ) : ℝ := Real.log Z / (4*L)
def cells (K L : ℕ) := 4*L*K+1
def price (K L : ℕ) : ℝ := spare L / (cells K L)
def gain (K L : ℕ) : ℝ := (price K L / 4^L)^L

theorem cells_pos (K L : ℕ) : 0 < cells K L := Nat.succ_pos _
theorem width_pos (hz : 1 < Z) (hl : 0 < L) : 0 < width Z L :=
  div_pos (Real.log_pos (by exact_mod_cast hz)) (by positivity)
theorem price_pos (K L : ℕ) : 0 < price K L := by
  have := cells_pos K L; exact div_pos (spare_pos L) (by positivity)
theorem price_le (K L : ℕ) : price K L ≤ 1 := by
  exact (div_le_self (spare_pos L).le (by exact_mod_cast cells_pos K L)).trans
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (show 1 ≤ 16*Real.exp (4*((L:ℝ)+7)) by
        linarith [Real.one_le_exp (by positivity : 0 ≤ 4*((L:ℝ)+7))]) |>.trans (by norm_num))

theorem cell_vol (hz : 1 < Z) (hl : 0 < L) (hy : X ≤ Z^K) (hp : p ∈ ps Y X) :
    ⌊Real.log p / width Z L⌋₊ ∈ range (cells K L) := by
  have hv := (mem_ps.mp hp).2.1
  have hpos := ps_pos _ hp
  have ht := (Real.log_le_log (by exact_mod_cast hpos : (0:ℝ) < p)
    (by exact_mod_cast hv)).trans (RedLog.log_bound (hpos.trans_le hv) hy)
  rw [mem_range,cells,Nat.lt_succ_iff]
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ (width_pos hz hl)]
  push_cast
  apply ht.trans
  unfold width
  exact le_of_eq (by field_simp)

theorem choose_cell (hz : 1 < Z) (hz' : Z ≤ Y) (hl : 0 < L)
    (hy : X ≤ Z^K) (hm : spare L < mass n Y X) :
    ∃ B ⊆ ps Y X, ∃ t : ℝ, Real.log Y ≤ t ∧ t ≤ Real.log X ∧
      (∀ p ∈ B, t ≤ Real.log p ∧ Real.log p ≤ t + width Z L) ∧
      price K L ≤ ∑ p ∈ B, excess (gauss n) p := by
  let f (p : ℕ) := ⌊Real.log p / width Z L⌋₊
  let B (i : ℕ) := (ps Y X).filter fun p => f p=i
  have he : ∑ i ∈ range (cells K L), ∑ p ∈ B i, excess (gauss n) p = mass n Y X :=
    sum_fiberwise_of_maps_to (fun p hp => cell_vol hz hl hy hp) _
  obtain ⟨i,hi,hg⟩ : ∃ i ∈ range (cells K L), price K L ≤ ∑ p ∈ B i, excess (gauss n) p := by
    by_contra! h
    apply hm.not_ge
    rw [← he]
    apply (sum_le_sum (fun i hi => (h i hi).le)).trans
    rw [sum_const,card_range,nsmul_eq_mul,price,mul_div_cancel₀ _ (by exact_mod_cast (cells_pos K L).ne')]
  let t := max (Real.log Y) (i*width Z L)
  have hv (p) (hp : p ∈ B i) : t ≤ Real.log p ∧ Real.log p ≤ t + width Z L := by
    obtain ⟨hp,hi⟩ := mem_filter.mp hp
    have h₁ : (0:ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast ps_pos _ hp)
    have h₂ := width_pos hz hl
    have h₃ : (i:ℝ) ≤ Real.log p / width Z L := hi ▸ Nat.floor_le (div_nonneg h₁ h₂.le)
    have h₄ : Real.log p / width Z L < (i:ℝ)+1 := hi ▸ Nat.lt_floor_add_one _
    rw [le_div_iff₀ h₂] at h₃
    rw [div_lt_iff₀ h₂,add_mul,one_mul] at h₄
    exact ⟨max_le (Real.log_le_log (by exact_mod_cast (show 0 < Y by omega))
      (by exact_mod_cast (mem_ps.mp hp).1.le)) h₃,
      h₄.le.trans (add_le_add_left (le_max_right ..) _)⟩
  obtain ⟨p,hp⟩ := nonempty_of_sum_ne_zero ((price_pos _ _).trans_le hg).ne'
  exact ⟨B i,filter_subset ..,t,le_max_left ..,(hv p hp).1.trans
    (Real.log_le_log (by exact_mod_cast ps_pos _ (mem_filter.mp hp).1)
      (by exact_mod_cast (mem_ps.mp (mem_filter.mp hp).1).2.1)),hv,hg⟩

end
end Joint
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}

theorem gain_bound (hk : 0 < K) (hf : Fine K Z) (hx : 0 < X)
    (hn : 8*n+1 ≤ Z^K) (hy : X ≤ Z^K) (hl : 0 < L) (hk' : k ≤ L)
    (hb : B ⊆ ps Z X)
    (hs : ∀ p ∈ B, t ≤ Real.log p ∧ Real.log p ≤ t+width Z L)
    (ht : 0 ≤ t) (hm : price K L ≤ ∑ p ∈ B, excess (gauss n) p)
    (hz : 24*4^L ≤ price K L * Z)
    (hu : k*(t+width Z L) ≤ Real.log X) (hu' : Real.log X ≤ k*t + Real.log Z) :
    gain K L - cost Z K ≤ pred 1 n Z X := by
  have hp := price_pos K L
  have h₁ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk'
  have h₂ := boost hk hf hx hy ht (le_add_of_nonneg_right (width_pos hf.1 hl).le)
    (gauss_valid hf.1 X n) hb hs hp hm
    ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 24)).trans hz) hu hu' le_rfl
  have hd : price K L / 4^L ≤ 1 := (div_le_self hp.le (one_le_pow₀ (by norm_num))).trans
    (price_le K L)
  have h₃ : gain K L ≤ (price K L/4^k)^k :=
    (pow_le_pow_of_le_one (by positivity) hd hk').trans
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hp.le (by positivity) h₁) k)
  have h₄ : -(cost Z K) ≤ pred 1 n Z X - part (ps Z X) (gauss n) (Real.log X) :=
    (abs_le.mp (pred_error hf hy hx hn 1)).1
  linarith only [h₃,h₂,h₄]

theorem pos_one (hk : 0 < K) (hf : Fine K Z) (hx : 0 < X)
    (hn : 8*n+1 ≤ Z^K) (hy : X ≤ Z^K) : 0 ≤ pred 1 n Z X :=
  (MainWeight.margin_pos hk).le.trans (MainWeight.expected_lower hk hf hx hy hn)

theorem ceil_multiple (ht : 0 < t) (hu : 0 < u) (ht' : 3*t ≤ 2*u) (hl : u ≤ L*t) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ L ∧ u ≤ 3*((k:ℝ)*t) ∧ 3*((k:ℝ)*t) ≤ 2*u := by
  let k := ⌈u/(3*t)⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk' : k ≤ L := Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hi := (div_le_iff₀ (by positivity : 0 < 3*t)).mp (Nat.le_ceil (u/(3*t)))
  have hh : (k:ℝ) < u/(3*t)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity),sub_mul,one_mul] at hh
  change u ≤ k*(3*t) at hi
  refine ⟨k,hk,hk',by linarith,?_⟩
  by_cases he : k=1
  · simpa [he] using ht'
  have hs : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  nlinarith only [hh,mul_le_mul_of_nonneg_right hs ht.le]

end
end Joint

end A262954
