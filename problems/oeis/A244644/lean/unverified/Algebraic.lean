import PiSource
import Increments

namespace ArchimedesCount
open OMA.S_oeis_a244644 OMA.R_oeis_a244644_R1

theorem pi_not_algebraic : Transcendental ℚ Real.pi := by
  intro h
  exact PiTr.pi_transcendental ((isAlgebraic_algebraMap_iff (S:=ℝ) (A:=ℂ) Complex.ofReal_injective).mpr h)

private noncomputable abbrev alg := algebraicClosure ℚ ℝ

private theorem sqrt_mem_alg {x : ℝ} (hx : x ∈ alg) : Real.sqrt x ∈ alg := by
  rcases le_or_gt 0 x with hp | hp
  · apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [Real.sq_sqrt hp]
    exact mem_algebraicClosure_iff.mp hx
  · rw [Real.sqrt_eq_zero_of_nonpos hp.le]
    exact alg.zero_mem

theorem polygon_algebraic (k : ℕ) : IsAlgebraic ℚ (pairSeq k).1 ∧ IsAlgebraic ℚ (pairSeq k).2 := by
  simp only [←mem_algebraicClosure_iff]
  change (pairSeq k).1 ∈ alg ∧ (pairSeq k).2 ∈ alg
  induction k with
  | zero =>
    change (2:ℝ)*Real.sqrt 3 ∈ alg ∧ (3:ℝ)∈alg
    exact ⟨alg.mul_mem (alg.natCast_mem 2) (sqrt_mem_alg (alg.natCast_mem 3)),alg.natCast_mem 3⟩
  | succ k ih =>
    have he : pairSeq (k+1) = step (pairSeq k) := Function.iterate_succ_apply' _ _ _
    rw [he]
    have hu := alg.div_mem (alg.mul_mem (alg.mul_mem (alg.natCast_mem 2) ih.1) ih.2) (alg.add_mem ih.1 ih.2)
    exact ⟨hu,sqrt_mem_alg (alg.mul_mem hu ih.2)⟩

theorem perimeter_avoids_threshold (n k : ℕ) : upp k - Real.pi ≠ 1/(10:ℝ)^n := by
  intro he
  apply pi_not_algebraic
  rw [show Real.pi = upp k - 1/(10:ℝ)^n by linarith]
  exact (polygon_algebraic k).1.sub (mem_algebraicClosure_iff.mp
    (alg.div_mem alg.one_mem (alg.pow_mem (alg.natCast_mem 10) n)))

theorem polygon_approaches {x : ℝ} (hx : Real.pi < x) : ∃ l : ℕ, upp l < x := by
  let a0 := upp 0-Real.pi
  have hpos := (error_products 0).2.2
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (a0/(x-Real.pi)) (by norm_num : 1<(4:ℝ))
  have h := error_compounded 0 l
  rw [zero_add] at h
  have hlt := (div_lt_iff₀ (sub_pos.mpr hx)).mp hl
  have hh : upp l-Real.pi < x-Real.pi := by
    apply (mul_lt_mul_iff_right₀ (show 0 < (4:ℝ)^l by positivity)).mp
    exact h.trans_lt hlt
  exact ⟨l,by linarith only [hh]⟩

theorem false_iff_polygon_witness : (¬ (type_of% @OMA.S_oeis_a244644.main)) ↔
    ∃ n k l : ℕ, (upp l)^3 * 10^n < 108*(4:ℝ)^k ∧ (upp k-upp l)*10^n > 1 := by
  constructor
  · intro hf
    rw [main_iff_all_good,not_forall] at hf
    obtain ⟨n,hn⟩ := hf
    let k := K n
    have h₁ : Real.pi < transition n k := (transition_above_iff ..).mpr (bracket n).2
    have h₂ : 1/(10:ℝ)^n < upp k-Real.pi := lt_of_le_of_ne (not_lt.mp hn) (perimeter_avoids_threshold n k).symm
    obtain ⟨l,hl⟩ := polygon_approaches (lt_min h₁ (show Real.pi < upp k - 1/(10:ℝ)^n by linarith))
    refine ⟨n,k,l,?_,?_⟩
    · have hh := (Odd.strictMono_pow (by decide : Odd 3)) (hl.trans_le (min_le_left _ _))
      change (upp l)^3 < (transition n k)^3 at hh
      rw [transition_cube] at hh
      exact (lt_div_iff₀ (by positivity)).mp hh
    · apply (div_lt_iff₀ (by positivity)).mp
      linarith [hl.trans_le (min_le_right _ _)]
  · rintro ⟨n,k,l,h₁,h₂⟩ hm
    have hu : Real.pi < upp l := by linarith [(error_products l).2.2]
    have hp : A*10^n < (4:ℝ)^k := by
      have hh := mul_lt_mul_of_pos_right ((Odd.strictMono_pow (by decide : Odd 3)) hu)
        (show 0<(10:ℝ)^n by positivity)
      unfold A; linarith
    have hg := (good_iff_cutoff n k).mpr (all_good_iff_cutoffs.mp (main_iff_all_good.mp hm) n k hp)
    have hg' := (lt_div_iff₀ (by positivity : 0 < (10:ℝ)^n)).mp hg
    have := mul_lt_mul_of_pos_right (sub_lt_sub_left hu (upp k)) (show 0<(10:ℝ)^n by positivity)
    linarith

end ArchimedesCount
