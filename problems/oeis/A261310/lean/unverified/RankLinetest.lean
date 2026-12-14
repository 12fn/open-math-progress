import RankSum
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Profile

variable {A t x y u v : ℕ}

theorem first_rank (ht : 46 ≤ t) (hx : 46 ≤ x) (hu : x ≤ t)
    (he : A ≤ u * 23 * x) :
    (A:ℚ) * (1/(x:ℚ) + 1/23 - 1/(t:ℚ)) ≤ t * (u:ℚ) := by
  have ht' : (46:ℚ) ≤ t := by exact_mod_cast ht
  have hx' : (46:ℚ) ≤ x := by exact_mod_cast hx
  have hu' : (x:ℚ) ≤ t := by exact_mod_cast hu
  have he' : (A:ℚ) ≤ (u:ℚ)*23*x := by exact_mod_cast he
  have h₁ : 0 < (x:ℚ) := by linarith
  have h₂ : 0 < (t:ℚ) := by linarith
  have hv : 0 ≤ 1/(x:ℚ) + 1/23 - 1/(t:ℚ) := by
    have := one_div_le_one_div_of_le h₁ hu'
    linarith
  apply (mul_le_mul_of_nonneg_right he' hv).trans
  have hh := mul_nonneg (show (0:ℚ) ≤ u by positivity)
    (mul_nonneg (show (0:ℚ) ≤ (t:ℚ) - 23 by linarith) (sub_nonneg.mpr hu'))
  field_simp
  linarith only [hh]

theorem append_rank (hy : 46 ≤ y) (hx : x ≤ t) (hu : u ≤ v)
    (he : A ≤ (v-u) * x * y) :
    (A:ℚ) * (1/(y:ℚ)) ≤ t * ((v:ℚ)-u) := by
  have he' : (A:ℚ) ≤ ((v:ℚ)-u)*x*y := by exact_mod_cast he
  have hh : (x:ℚ) ≤ t := by exact_mod_cast hx
  have ht : (u:ℚ) ≤ v := by exact_mod_cast hu
  have hp : 0 < (y:ℚ) := by exact_mod_cast (by omega : 0 < y)
  rw [←mul_div_assoc,mul_one]
  apply (div_le_iff₀ hp).mpr
  apply he'.trans
  rw [mul_comm ((v:ℚ)-u)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ht)) hp.le



theorem rank_sum {S : Finset ℕ} (rank x : ℕ → ℕ) (ht : 46 ≤ t)
    (hs : S.Nonempty)
    (hx : ∀ i ∈ S, 46 ≤ x i ∧ x i ≤ t)
    (hf : ∀ i ∈ S, A ≤ rank i * 23 * x i)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i < j → rank i ≤ rank j ∧
      A ≤ (rank j - rank i)*x i*x j) :
    ∃ j ∈ S, (A:ℚ) * ((∑ i ∈ S, 1/(x i:ℚ)) + 1/23 - 1/t) ≤ (t:ℚ)*rank j := by
  induction S using Finset.induction_on_max with
  | empty => simp at hs
  | insert j S hj ih =>
    have hh : j ∈ insert j S := mem_insert_self _ _
    have hi : S ⊆ insert j S := subset_insert _ _
    have hn : j ∉ S := fun h => (hj j h).false
    refine ⟨j,hh,?_⟩
    rw [sum_insert hn]
    rcases S.eq_empty_or_nonempty with he | hu
    · rw [he,sum_empty,add_zero]
      exact first_rank ht (hx j hh).1 (hx j hh).2 (hf j hh)
    obtain ⟨i,hi',hv⟩ := ih hu (fun i ha => hx i (hi ha)) (fun i ha => hf i (hi ha))
      (fun i ha k hk => hp i (hi ha) k (hi hk))
    have he := hp i (hi hi') j hh (hj i hi')
    have hd := append_rank (hx j hh).1 (hx i (hi hi')).2 he.1 he.2
    linarith only [hv,hd]

theorem rank_dues {S : Finset ℕ} (rank x : ℕ → ℕ) (ht : 46 ≤ t)
    {K : ℕ} (hk : 0 < K)
    (hx : ∀ i ∈ S, 46 ≤ x i)
    (hu : ∀ i ∈ S, rank i ≤ K)
    (hf : ∀ i ∈ S, 830*K ≤ rank i * 23 * x i)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i < j → rank i ≤ rank j ∧
      830*K ≤ (rank j - rank i)*x i*x j) : dues S x t ≤ cap t := by
  let F := S.filter (fun i => x i ≤ t)
  have hF : F ⊆ S := filter_subset _ _
  rw [dues]
  rcases F.eq_empty_or_nonempty with he|hn
  · rw [show S.filter (fun i => x i ≤ t) = ∅ from he,sum_empty]
    exact cap_pos ht
  obtain ⟨j,hj,hv⟩ := rank_sum rank x ht hn
    (fun i hi => ⟨hx i (hF hi),(mem_filter.mp hi).2⟩)
    (fun i hi => hf i (hF hi))
    (fun i hi j hj => hp i (hF hi) j (hF hj))
  have hh := hv.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu j (hF hj) :
    (rank j:ℚ) ≤ K) (by positivity))
  push_cast at hh
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < K by exact_mod_cast hk)
  unfold cap
  change (K:ℚ) * (∑ i ∈ F, 1/(x i:ℚ)) ≤ _
  linarith only [hh]

end ZeroSpacing.Profile

