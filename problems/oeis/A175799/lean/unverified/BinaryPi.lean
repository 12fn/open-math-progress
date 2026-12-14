import Range

namespace PiPrefix

structure AffineBlock where
  offset : ℤ
  slope : ℤ
  denom : ℕ

def AffineBlock.combine (a b : AffineBlock) : AffineBlock :=
  ⟨a.offset*b.denom + a.slope*b.offset, a.slope*b.slope, a.denom*b.denom⟩

noncomputable def AffineBlock.apply (a : AffineBlock) (x : ℝ) : ℝ :=
  (a.offset+a.slope*x)/a.denom

theorem AffineBlock.combine_apply (a b : AffineBlock) (ha : 0 < a.denom) (hb : 0 < b.denom)
    (x : ℝ) : (a.combine b).apply x = a.apply (b.apply x) := by
  simp only [combine, apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp; ring

def momentBlock (q k : ℕ) : ℕ → AffineBlock
  | 0 => ⟨q^2, -((2*k+1 : ℕ) : ℤ), (2*k+1)*q^2⟩
  | h+1 => (momentBlock q k h).combine (momentBlock q (k+2^h) h)

theorem momentBlock_pos {q : ℕ} (hq : 0 < q) (k h : ℕ) : 0 < (momentBlock q k h).denom := by
  induction h generalizing k with
  | zero => simp [momentBlock]; positivity
  | succ h ih => exact Nat.mul_pos (ih _) (ih _)

theorem momentBlock_correct {q : ℕ} (hq : 0 < q) (k h : ℕ) :
    moment q k = (momentBlock q k h).apply (moment q (k+2^h)) := by
  induction h generalizing k with
  | zero =>
    have he := moment_step q k hq
    simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat, AffineBlock.apply, momentBlock, pow_zero, Int.cast_pow] at *
    have hq' : (q : ℝ) ≠ 0 := by positivity
    have hden : (2*(k:ℝ)+1) ≠ 0 := by positivity
    field_simp at he ⊢
    push_cast
    linarith
  | succ h ih =>
    rw [momentBlock, AffineBlock.combine_apply _ _ (momentBlock_pos hq ..) (momentBlock_pos hq ..)]
    calc
      _ = _ := ih k
      _ = _ := by
        congr 1
        rw [ih (k+2^h), pow_succ]
        congr 2 <;> omega

def fastAtanBox (q D h : ℕ) : ℤ × ℤ :=
  let a := momentBlock q 0 h
  let m := (q*a.denom : ℕ)
  ((D * (a.offset + min a.slope 0)) / (m : ℤ), (D * (a.offset + max a.slope 0)) / (m : ℤ) + 1)

theorem fastAtanBox_correct {q : ℕ} (hq : 0 < q) (D h : ℕ) :
    Encloses (fastAtanBox q D h) (D * Real.arctan (q : ℝ)⁻¹) := by
  let a := momentBlock q 0 h
  let x := moment q (0+2^h)
  have hden : 0 < a.denom := momentBlock_pos hq .. 
  have hx : 0 ≤ x ∧ x ≤ 1 := moment_bounds .. 
  have hmul : (min a.slope 0 : ℤ) ≤ (a.slope : ℝ)*x ∧
      (a.slope : ℝ)*x ≤ (max a.slope 0 : ℤ) := by
    by_cases hs : 0 ≤ a.slope
    · rw [min_eq_right hs, max_eq_left hs]; push_cast
      have hs' : (0:ℝ) ≤ a.slope := by exact_mod_cast hs
      exact ⟨mul_nonneg hs' hx.1, by simpa using mul_le_mul_of_nonneg_left hx.2 hs'⟩
    · have hs' := le_of_lt (lt_of_not_ge hs)
      rw [min_eq_left hs', max_eq_right hs']; push_cast
      have hsR : (a.slope : ℝ) ≤ 0 := by exact_mod_cast hs'
      exact ⟨by simpa using mul_le_mul_of_nonpos_left hx.2 hsR, mul_nonpos_of_nonpos_of_nonneg hsR hx.1⟩
  have he : (D : ℝ)*Real.arctan (q : ℝ)⁻¹ =
      D * (a.offset + a.slope*x) / ((q*a.denom : ℕ) : ℝ) := by
    rw [← moment_zero q hq, momentBlock_correct hq 0 h]
    change _ * (((a.offset : ℝ)+a.slope*x)/a.denom/q) = _
    push_cast; ring
  rw [he]
  have hlo := (quotient_window ((D : ℤ) * (a.offset + min a.slope 0)) (q*a.denom)).1
  have hhi := (quotient_window ((D : ℤ) * (a.offset + max a.slope 0)) (q*a.denom)).2
  constructor
  · apply hlo.trans
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_add]
    gcongr
    exact hmul.1
  · change _ ≤ (((D : ℤ) * (a.offset + max a.slope 0) / ((q*a.denom : ℕ) : ℤ) + 1 : ℤ) : ℝ)
    rw [Int.cast_add, Int.cast_one]
    apply le_trans _ hhi
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_add]
    gcongr
    exact hmul.2

def fastPiBox (D h k : ℕ) : ℤ × ℤ :=
  let a := fastAtanBox 5 D h
  let b := fastAtanBox 239 D k
  (16*a.1-4*b.2,16*a.2-4*b.1)

theorem fastPiBox_correct (D h k : ℕ) : Encloses (fastPiBox D h k) (D*Real.pi) := by
  obtain ⟨hal,hau⟩ := fastAtanBox_correct (q := 5) (by decide) D h
  obtain ⟨hbl,hbu⟩ := fastAtanBox_correct (q := 239) (by decide) D k
  norm_num only [Nat.cast_ofNat] at hal hau hbl hbu
  have hm := congrArg (fun x : ℝ => (D : ℝ)*x) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  dsimp [Encloses, fastPiBox]; push_cast
  constructor <;> linarith

theorem floor_from_fastPiBox (N D h k M : ℕ) (hD : 0 < D)
    (hl : (M * D : ℕ) ≤ (fastPiBox (D*10^N) h k).1)
    (hu : (fastPiBox (D*10^N) h k).2 < ((M+1)*D : ℕ)) :
    ⌊Real.pi * 10^N⌋₊ = M := by
  obtain ⟨hal, hau⟩ := fastPiBox_correct (D*10^N) h k
  have hlo : ((M*D : ℕ) : ℝ) ≤ ((fastPiBox (D*10^N) h k).1 : ℝ) := by exact_mod_cast hl
  have hup : ((fastPiBox (D*10^N) h k).2 : ℝ) < (((M+1)*D : ℕ) : ℝ) := by exact_mod_cast hu
  have h1 := hlo.trans hal
  have h2 := hau.trans_lt hup
  push_cast at h1 h2
  apply (Nat.floor_eq_iff (by positivity)).mpr
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  constructor
  · apply (mul_le_mul_iff_left₀ hD').mp; linarith only [h1]
  · apply (mul_lt_mul_iff_left₀ hD').mp; linarith only [h2]

end PiPrefix
