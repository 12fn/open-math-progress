import Lgrid
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def strip (R : ℕ) (z : ℝ) (b : ℕ) :=
  (Nat.primesLE (sizeR R)).filter fun r : ℕ =>
    |Real.log b + Real.log r - z| ≤ 20 * (R:ℝ)^2

lemma strip_sum {R : ℕ} (hr : 1 ≤ R) (hu : logScale R ≤ 5*R)
    (hx : 1 ≤ Real.log (sizeR R)) (z : ℝ) (b : ℕ) :
    ∑ r ∈ strip R z b, logShare r ≤ 100 * (R:ℝ)^2 := by
  let S := strip R z b
  rcases S.eq_empty_or_nonempty with h|h
  · rw [show strip R z b = ∅ from h,sum_empty]; positivity
  let m := S.min' h
  let n := S.max' h
  have hm : m ∈ S := min'_mem _ _
  have hn : n ∈ S := max'_mem _ _
  have hmn : m ≤ n := min'_le _ _ hn
  obtain ⟨hm',hd⟩ := mem_filter.mp hm
  obtain ⟨hn',he⟩ := mem_filter.mp hn
  obtain ⟨hnX,hp⟩ := Nat.mem_primesLE.mp hn'
  have hsub : (Nat.primesLE m).erase m ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨hp,hp'⟩ := Nat.mem_primesLE.mp (mem_of_mem_erase hp)
    exact Nat.mem_primesLE.mpr ⟨hp.trans hmn,hp'⟩
  have hS : S ⊆ Nat.primesLE n \ (Nat.primesLE m).erase m := by
    intro p hp
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_max' _ _ hp,
      (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩,?_⟩
    intro hh
    exact (mem_erase.mp hh).1 (le_antisymm (Nat.mem_primesLE.mp
      (mem_of_mem_erase hh)).1 (min'_le _ _ hp))
  have hl := logShare_small (Nat.mem_primesLE.mp hm').2.pos m
  have ht := logShare_upper hp.two_le
  rw [← sum_sdiff hsub] at ht
  refine (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => logShare_nn _)).trans ?_
  have hlog := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < n) (Nat.cast_le.mpr hnX)
  have hw := (Real.log_le_log (by positivity : (0:ℝ) < 1 + Real.log n)
    (add_le_add_right hlog 1)).trans (log_add_le hx)
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  unfold logScale at hu
  nlinarith only [ht,hl,hw,hu,(abs_le.mp he).2,(abs_le.mp hd).1,hr',
    mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg R : (0:ℝ) ≤ R)]
#print axioms strip_sum
end OMA.A277312
