import Exact

namespace ArchimedesCount
open OMA.S_oeis_a244644 OMA.R_oeis_a244644_R1

theorem error_contracts (k : ℕ) : 4*(upp (k+1)-Real.pi) < upp k-Real.pi := by
  have h1 := (cutoff_bounds (k+1)).2.trans (margin_lt _)
  have h2 := (cutoff_bounds k).1
  have hbig : 1/9 < 4*b := by
    have hh : (3:ℝ)^2 < Real.pi^2 := by gcongr; exact Real.pi_gt_three
    unfold b
    linarith
  have hh : cutoff (k+1) < 4*cutoff k := by linarith
  unfold cutoff at hh
  rw [pow_succ] at hh
  have he : 4*A/(upp k-Real.pi) < A/(upp (k+1)-Real.pi) := by rw [mul_div_assoc]; linarith
  have hlo := (error_products k).2.2
  have hhi := (error_products (k+1)).2.2
  have h := (div_lt_div_iff₀ hlo hhi).mp he
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < A)).mp
  linarith only [h]

theorem error_compounded (k d : ℕ) :
    (4:ℝ)^d*(upp (k+d)-Real.pi) ≤ upp k-Real.pi := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hg := mul_le_mul_of_nonneg_left (error_contracts (k+d)).le (by positivity : 0 ≤ (4:ℝ)^d)
    rw [pow_succ]
    simpa only [Nat.add_assoc,mul_assoc] using hg.trans ih

theorem ceil_power (d : ℕ) : (10:ℝ)^d ≤ (4:ℝ)^⌈(d:ℝ)*α⌉₊ := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) (Nat.le_ceil ((d:ℝ)*α))
  rw [Real.rpow_natCast] at h
  convert h using 1
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4),
    show Real.log 4*((d:ℝ)*α) = d * Real.log 10 by unfold α; field_simp]
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem upper_increment (n d : ℕ) : a (n+d) ≤ a n + ⌈(d:ℝ)*α⌉₊ := by
  apply Nat.sInf_le
  change Good (n+d) _
  unfold Good
  apply (lt_div_iff₀ (by positivity)).mpr
  have h := (lt_div_iff₀ (by positivity : 0 < (10:ℝ)^n)).mp (first_good n)
  have he := error_compounded (a n) ⌈(d:ℝ)*α⌉₊
  have hm := mul_le_mul_of_nonneg_right (ceil_power d) (error_products (a n+⌈(d:ℝ)*α⌉₊)).2.2.le
  have h' := mul_le_mul_of_nonneg_right (hm.trans he) (by positivity : 0 ≤ (10:ℝ)^n)
  rw [pow_add]
  linarith only [h',h]

theorem phase_add (n d : ℕ) :
    K n + ⌊(d:ℝ)*α⌋₊ ≤ K (n+d) := by
  apply (Nat.le_floor_iff (phase_nonneg _)).mpr
  push_cast
  have h : (K n:ℝ) ≤ (n:ℝ)*α+c₀ := Nat.floor_le (phase_nonneg n)
  have h' := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) alpha_pos.le)
  linarith

theorem lower_increment_of_good {n : ℕ} (h : a n = K n) (d : ℕ) :
    a n + ⌊(d:ℝ)*α⌋₊ ≤ a (n+d) := by
  rw [h]
  exact (phase_add n d).trans (floor_le_count _)

theorem exceptional_lower_violation {n : ℕ} (he : a n ≠ K n) (N : ℕ) :
    ∃ d ≥ N, a (n+d) < a n + ⌊(d:ℝ)*α⌋₊ := by
  have hs := (floor_or_succ n).resolve_left he
  let x := (n:ℝ)*α+c₀
  let Δ := 1-Int.fract x
  have hΔ : 0 < Δ := sub_pos.mpr (Int.fract_lt_one _)
  have hΔ1 : Δ ≤ 1 := by dsimp [Δ]; linarith [Int.fract_nonneg x]
  obtain ⟨M,hM⟩ := count_eq_away (show 1-Δ/2 < 1 by linarith)
  obtain ⟨d,hd,hf⟩ := visit_open_interval (max N M) 0 0 (Δ/2) le_rfl (by linarith) (by linarith)
  simp only [add_zero] at hf
  let m := ⌊(d:ℝ)*α⌋₊
  have hy : (d:ℝ)*α-(m:ℝ) = Int.fract ((d:ℝ)*α) := by
    dsimp [m]
    simpa only [← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) alpha_pos.le),Int.cast_natCast]
      using Int.self_sub_floor ((d:ℝ)*α)
  have hx : x - (K n:ℝ) = Int.fract x := phase_sub n
  have hu : (↑(n+d):ℝ)*α+c₀ < ↑(K n+m)+1 := by
    push_cast
    dsimp [Δ,x] at *
    linarith [hf.2]
  have hsum : K (n+d) = K n + m :=
    le_antisymm (by
      have h := Nat.floor_le (phase_nonneg (n+d))
      change (↑(K (n+d)):ℝ) ≤ _ at h
      have hh : (↑(K (n+d)):ℝ) < ↑(K n + m + 1) := by simpa using h.trans_lt hu
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hh)) (phase_add n d)
  have hf' : Int.fract ((↑(n+d):ℝ)*α+c₀) ≤ 1-Δ/2 := by
    rw [← phase_sub,hsum]
    push_cast
    dsimp [Δ,x] at *
    linarith [hf.2]
  have ha := hM (n+d) (by omega) hf'
  refine ⟨d,by omega,?_⟩
  rw [ha,hsum,hs]
  omega

theorem main_iff_lower_increments : (type_of% @OMA.S_oeis_a244644.main) ↔
    ∀ n d : ℕ, a n + ⌊(d:ℝ)*α⌋₊ ≤ a (n+d) := by
  rw [main_iff_all_good]
  constructor
  · intro hg n d
    exact lower_increment_of_good ((count_eq_iff_good n).mpr (hg n)) d
  · intro h n
    apply (count_eq_iff_good n).mp
    by_contra he
    obtain ⟨d,_,hd⟩ := exceptional_lower_violation he 0
    exact hd.not_ge (h n d)

end ArchimedesCount
