import Vlarge
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def HasPrecursors (P : ℕ → ℕ → Prop) (R p k : ℕ) :=
  ∃ m g t : ℕ, 2 < m ∧ 0 < g ∧ g ≤ peers R ∧ jump R ≤ t ∧
    rowP m g t = p ∧ m*rowQ g t = k ∧ (rowQ g t).Prime ∧
    rowQ g t = k.primeFactors.sup id ∧ RowRich P R m g t

lemma large_rows :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
    ∃ m g t : ℕ, 2 < m ∧ 0 < g ∧ g ≤ peers R ∧ jump R ≤ t ∧
      rowP m g t = p ∧ m*rowQ g t = k ∧ (rowQ g t).Prime ∧
      rowQ g t = k.primeFactors.sup id := by
  obtain ⟨s,hs,ha⟩ := peers_scale
  refine ⟨_,hs.union (smooth_light.image gapPrime),?_⟩
  filter_upwards [ha,eventually_ge_atTop 1] with R h hr p hp he Y hpY hy hout k hk hw
  rw [mem_union,not_or] at hout
  exact later_row hp (scale_prime he hr) hk hw hpY (h p hp he Y hpY hy hout.1 k hk hw) hout.2

theorem precursor_regular (P : ℕ → ℕ → Prop) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → P p k →
      HasPrecursors P R p k := by
  apply (large_rows.and (rich_rows P)).imp_all
  intro R p hp _ h k hk hw ha
  obtain ⟨m,g,t,hm,hg,hg',ht,hep,hek,hq,hmax⟩ := h.1 k hk hw
  refine ⟨m,g,t,hm,hg,hg',ht,hep,hek,hq,hmax,
    h.2 m g t (by omega) hg ht hep ⟨hq,?_,?_,?_,?_⟩⟩ <;>
    simp only [hep,hek] <;> assumption

def LeastRow (p k : ℕ) := ∀ j < k, j - carmichael j ≠ p

lemma least_row {p : ℕ} (h : ∃ k < p^2, k - carmichael k = p) :
    ∃ k < p^2, k - carmichael k = p ∧ LeastRow p k := by
  classical
  obtain ⟨hk,he⟩ := Nat.find_spec h
  refine ⟨Nat.find h,hk,he,fun j hj he' => ?_⟩
  exact Nat.find_min h hj ⟨hj.trans hk,he'⟩

theorem least_row_regular (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    Regular fun R p => ∃ k < p^2, k - carmichael k = p ∧ LeastRow p k ∧
      HasPrecursors LeastRow R p k := by
  obtain ⟨N,hN⟩ := witness_if_finite hf
  apply (precursor_regular LeastRow).imp
  filter_upwards [eventually_ge_atTop 1,level_tendsto.eventually (eventually_ge_atTop N)]
    with R hr hn p hp hs hh
  obtain ⟨k,hk,he,hl⟩ := least_row (hN p (hn.trans_lt (scale_prime hs hr)) hp)
  exact ⟨k,hk,he,hl,hh k hk he hl⟩
#print axioms least_row_regular
end OMA.A277312
