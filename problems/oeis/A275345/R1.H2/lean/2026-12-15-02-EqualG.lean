import SizeG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.last_ladder (h : MatchAt (a ::ₘ s) (a ::ₘ t) u) :
    ∃ k, 0 < k ∧ k ≤ s.sum ∧ (ladder s - ladder t) k ≠ 0 ∧
      ∀ j, k < j → j ≤ s.sum → (ladder s - ladder t) j = 0 := by
  have hd := h.hd
  simp only [Multiset.sum_cons, add_right_inj] at hd
  let I := (Finset.range (s.sum+1)).filter fun j => (ladder s - ladder t) j ≠ 0
  have hi : I.Nonempty := by
    by_contra hn
    apply h.gen_ne
    rw [head_formula, head_formula, ← hd]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he : ladder s i = ladder t i := by
      by_contra hn'
      exact hn ⟨i,Finset.mem_filter.mpr ⟨hi, sub_ne_zero.mpr hn'⟩⟩
    rw [he]
  obtain ⟨hm,hv⟩ := Finset.mem_filter.mp (I.max'_mem hi)
  have hpos : 0 < I.max' hi := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hv
    simp [ladder, counts, sigPolyVal_one] at hv
  refine ⟨_, hpos, Nat.le_of_lt_succ (Finset.mem_range.mp hm),hv,?_⟩
  intro j hj hj'
  by_contra h0
  exact hj.not_ge (Finset.le_max' I j
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩))

lemma MatchAt.same_bound (h : MatchAt (a ::ₘ s) (a ::ₘ t) u) (ha : s.sum ≤ a) :
    ∃ k, 0 < k ∧ k ≤ s.sum ∧ (a : ℝ)+1 ≤ k * weightSum (ladder s - ladder t) k := by
  have hd := h.hd
  simp only [Multiset.sum_cons, add_right_inj] at hd
  obtain ⟨z,hn,hz,_,he⟩ := h.equation hd.ge
  rw [← hd,Nat.sub_self,pow_zero,one_mul] at he
  obtain ⟨k,hk,hk',hnz,hv⟩ := h.last_ladder
  have h0 := tower_cut a z hk' hv
  rw [tower_sub,he,sub_self,eq_comm] at h0
  have hh := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hn)
  refine ⟨k,hk,hk',?_⟩
  have ht := tower_bound _ (B := 0) hz hk (hk'.trans ha) hnz (by rw [hh,norm_zero,mul_zero])
  simpa using ht


def tailCap (s t : Multiset ℕ) : ℝ :=
  max (s.sum : ℝ) (max (s.sum * (weightSum (ladder t) t.sum + weightSum (ladder s) s.sum))
    (∑ k ∈ Finset.range (s.sum+1), k * weightSum (ladder s - ladder t) k)) + s.sum

lemma MatchAt.oriented_cap (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hl : t.sum ≤ s.sum) :
    ((a ::ₘ s).sum : ℝ) ≤ tailCap s t := by
  rw [tailCap, Multiset.sum_cons, Nat.cast_add]
  apply add_le_add_left
  by_cases ha : s.sum ≤ a
  · apply le_max_of_le_right
    rcases hl.eq_or_lt with he|he
    · have hd := h.hd
      rw [Multiset.sum_cons, Multiset.sum_cons, he] at hd
      obtain rfl : b = a := by omega
      obtain ⟨k,hk,hk',hb⟩ := h.same_bound ha
      apply le_max_of_le_right
      apply le_trans (le_trans (le_add_of_nonneg_right zero_le_one) hb)
      exact Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) * weightSum (ladder s - ladder t) j)
        (fun j _ => mul_nonneg (by positivity) (weightSum_pos _ _)) (Finset.mem_range.mpr (by omega))
    · apply le_max_of_le_left
      exact le_trans (le_add_of_nonneg_right zero_le_one) (h.diff_bound he ha)
  · apply le_max_of_le_left
    exact_mod_cast le_of_not_ge ha

lemma MatchAt.tail_cap (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) :
    ((a ::ₘ s).sum : ℝ) ≤ max (tailCap s t) (tailCap t s) := by
  rcases le_total t.sum s.sum with hl|hl
  · exact le_max_of_le_left (h.oriented_cap hl)
  · rw [h.hd]
    exact le_max_of_le_right (h.flip.oriented_cap hl)

end
end Granvik
