import Pointwise
namespace A270706
open Finset
noncomputable section

def partRows (n X b k : ℕ) (u : Finset ℕ) :=
  ∑ q ∈ Icc 1 (cutoff n) \ u, if Nat.log 2 q = k then row n (cutoff n) X b q else 0

lemma sum_partRows (n X b : ℕ) (u : Finset ℕ) :
    ∑ k ∈ range (Nat.log 2 (cutoff n)+1), partRows n X b k u = tailRows n X b u := by
  unfold partRows tailRows
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have h := (mem_Icc.mp (mem_sdiff.mp hq).1).2
  rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h)))]

theorem obstruction_band {B : ℕ} (hb : 2 ≤ B) :
    ∃ u : Finset ℕ, Icc 1 B ⊆ u ∧ u ⊆ Icc 1 (B^rangePower) ∧
    ∀ {n X : ℕ}, B^rangePower ≤ cutoff n → X ≤ cutoff n →
      80*((B^rangePower:ℕ):ℝ)^2*penalty B ≤ X → G (3*X) < cutoff n →
      ¬ DoubleRep n → ∃ b ∈ range 3, ∃ k ≤ Nat.log 2 (cutoff n),
        (X:ℝ) ≤ (Nat.log 2 (cutoff n)+1:ℕ)*(-(8*penalty B*partRows n X b k u)) := by
  obtain ⟨u,h1,h2,h3⟩ := large_tail hb
  refine ⟨u,h1,h2,?_⟩
  intro n X hd hx ht hg hf
  obtain ⟨b,hb',he⟩ := h3 hd hx ht hg hf
  refine ⟨b,hb',?_⟩
  let L := Nat.log 2 (cutoff n)+1
  let f := fun k => -(8*penalty B*partRows n X b k u)
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range L) f ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),?_⟩
  have hh := sum_le_sum (s := range L) (fun i hi => hmax i hi)
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  have e : ∑ i ∈ range L, f i = -(8*penalty B*tailRows n X b u) := by
    unfold f L
    rw [sum_neg_distrib,←mul_sum,sum_partRows]
  rw [e] at hh
  exact he.trans hh

end
end A270706
#print axioms A270706.obstruction_band
