import Mathlib

namespace ArchimedesCount

private def termDen (m i : ℕ) := (2*i+1)*m^(2*i+1)

private def scaledAtan (S m : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => scaledAtan S m i + (-1)^i * (S / termDen m i : ℕ)

private theorem atan_rounding (S m : ℕ) (hm : 0 < m) (n : ℕ) :
    |(S:ℝ)*(∑ i ∈ Finset.range n, (-1:ℝ)^i * (1/(termDen m i:ℝ))) -
      (scaledAtan S m n:ℝ)| ≤ n := by
  induction n with
  | zero => simp [scaledAtan]
  | succ n ih =>
    let d := termDen m n
    have hd : 0 < d := by dsimp [d,termDen]; positivity
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have h₁ : ((S/d:ℕ):ℝ) ≤ (S:ℝ)/d := Nat.cast_div_le
    have h₂ : (S:ℝ) < (d:ℝ)*(((S/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ S hd
    have herr : |(S:ℝ)/d-((S/d:ℕ):ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      have := (div_lt_iff₀ hd').mpr (show (S:ℝ) < (((S/d:ℕ):ℝ)+1)*d by linarith)
      linarith
    have hs : |(-1:ℝ)^n*((S:ℝ)/d-((S/d:ℕ):ℝ))| ≤ 1 := by simpa [abs_mul] using herr
    rw [Finset.sum_range_succ,scaledAtan]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,Nat.cast_succ]
    calc
      _ = |((S:ℝ)*(∑ i ∈ Finset.range n, (-1:ℝ)^i * (1/(termDen m i:ℝ))) -
          (scaledAtan S m n:ℝ)) + (-1:ℝ)^n*((S:ℝ)/d-((S/d:ℕ):ℝ))| := by
        congr 1
        dsimp [d]
        ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add ih hs)

theorem scaled_atan_bounds (S m k : ℕ) (hm : 1 < m)
    (tail : S ≤ termDen m (2*k)) :
    (scaledAtan S m (2*k):ℝ) - (2*k:ℕ) ≤ S*Real.arctan (m:ℝ)⁻¹ ∧
    (S:ℝ)*Real.arctan (m:ℝ)⁻¹ ≤ (scaledAtan S m (2*k):ℝ) + (2*k:ℕ)+1 := by
  let f := fun i => 1/(termDen m i:ℝ)
  have hm0 : 0 < m := by omega
  have hm1 : 1 < (m:ℝ) := by exact_mod_cast hm
  have hfl : Antitone f := by
    intro i j hij
    apply one_div_le_one_div_of_le (by unfold termDen; positivity)
    exact_mod_cast (show termDen m i ≤ termDen m j by
      unfold termDen
      gcongr)
  have hser := (Real.hasSum_arctan (x:=(m:ℝ)⁻¹)
    (by rw [Real.norm_eq_abs,abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hm1)).tendsto_sum_nat
  have hs : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, (-1:ℝ)^i*f i)
      Filter.atTop (nhds (Real.arctan (m:ℝ)⁻¹)) := by
    simpa [f,termDen,one_div,mul_inv_rev,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hser
  have hLo := mul_le_mul_of_nonneg_left (hfl.alternating_series_le_tendsto hs k) (Nat.cast_nonneg (α:=ℝ) S)
  have hHi := mul_le_mul_of_nonneg_left (hfl.tendsto_le_alternating_series hs k) (Nat.cast_nonneg (α:=ℝ) S)
  rw [Finset.sum_range_succ] at hHi
  simp only [even_two,Even.mul_right,Even.neg_pow,one_pow,one_mul] at hHi
  have ht : (S:ℝ)*f (2*k) ≤ 1 := by
    change (S:ℝ)*(1/(termDen m (2*k):ℝ)) ≤ 1
    rw [mul_one_div,div_le_one (by unfold termDen; positivity)]
    exact_mod_cast tail
  have hh := abs_le.mp (atan_rounding S m hm0 (2*k))
  change _ ≤ (S:ℝ)*(∑ i ∈ Finset.range (2*k), (-1:ℝ)^i*f i) - (scaledAtan S m (2*k):ℝ) ∧ _ at hh
  constructor <;> nlinarith only [hh.1,hh.2,hLo,hHi,ht]

theorem machin_bounds (s k l : ℕ) (L U : ℤ)
    (check : s ≤ termDen 5 (2*k) ∧ s ≤ termDen 239 (2*l) ∧
      L ≤ 16*(scaledAtan s 5 (2*k)-2*k)-4*(scaledAtan s 239 (2*l)+2*l+1) ∧
      16*(scaledAtan s 5 (2*k)+2*k+1)-4*(scaledAtan s 239 (2*l)-2*l) ≤ U) :
    (L:ℝ) ≤ s*Real.pi ∧ (s:ℝ)*Real.pi ≤ U := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := check
  obtain ⟨a,b⟩ := scaled_atan_bounds s 5 k (by decide) h₁
  obtain ⟨c,d⟩ := scaled_atan_bounds s 239 l (by decide) h₂
  have e := congrArg ((s:ℝ)*·) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  push_cast at a b c d
  have h₃' : (L:ℝ) ≤ 16*((scaledAtan s 5 (2*k):ℝ)-2*k)-4*((scaledAtan s 239 (2*l):ℝ)+2*l+1) := by exact_mod_cast h₃
  have h₄' : 16*((scaledAtan s 5 (2*k):ℝ)+2*k+1)-4*((scaledAtan s 239 (2*l):ℝ)-2*l) ≤ U := by exact_mod_cast h₄
  norm_num only [Nat.cast_ofNat] at a b c d
  constructor <;> nlinarith only [a,b,c,d,e,h₃',h₄']

end ArchimedesCount
