import GlobalSearch
namespace A270706.Pocket
open Finset Real Filter Smooth Average Curve
open scoped Topology
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma slope_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, (600000000000000:ℝ)*(penalty B)^3 ≤ ε*B := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((600000000000000/ε)^2))
  filter_upwards [ht,scaled_log 38403 (degree*(3*2)),eventually_ge_atTop 2] with B hb hp hh
  change (600000000000000/ε)^2 ≤ B at hb
  rw [pow_mul,pow_mul] at hp
  change (penalty B ^ 3)^2 ≤ B at hp
  rw [mul_comm,←div_le_iff₀' he,mul_div_assoc]
  nlinarith [sq_nonneg ((penalty B)^3 - 600000000000000/ε)]

theorem short_search {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ range m →
      (∀ n ∈ E, ¬Rich n A) → (E.card:ℝ) ≤ ε*m := by
  obtain ⟨B,hB,hs⟩ := (large_late.and (slope_small he)).exists
  have hb := hB.hb
  refine ⟨3*B,by positivity,?_⟩
  filter_upwards [rich_global hB] with m hm E hE hf
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < B)
  linarith [hm E hE hf,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) m)]

def missed (f : ℕ → ℝ) (m : ℕ) := (range m).filter fun n => ¬Rich n (f n)

theorem search_density {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun m : ℕ => ((missed f m).card:ℝ)/m) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨A,_,hA⟩ := short_search (by linarith : 0 < ε/3)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hf.eventually (eventually_ge_atTop A))
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (3*k/ε))
  filter_upwards [hA,eventually_ge_atTop 1,ht] with m hm h1 h2
  let E := missed f m \ range k
  have hE : E ⊆ range m := fun n hn => (mem_filter.mp (mem_sdiff.mp hn).1).1
  have hE' : (E.card:ℝ) ≤ ε/3*m := by
    apply hm E hE
    intro n hn h
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hn
    exact (mem_filter.mp hi).2 (h.mono (hk n (le_of_not_gt (mt mem_range.mpr ho))))
  have hc : (missed f m).card ≤ E.card + k := by
    rw [show E = missed f m \ range k by rfl,card_sdiff,inter_comm]
    have hh := card_le_card (inter_subset_right (s₁:=missed f m) (s₂:=range k))
    rw [card_range] at hh
    omega
  change 3*(k:ℝ)/ε ≤ m at h2
  rw [div_le_iff₀ he] at h2
  have hc' : ((missed f m).card:ℝ) ≤ E.card + (k:ℝ) := by exact_mod_cast hc
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  linarith [mul_pos he (by positivity : (0:ℝ) < m)]
#print axioms search_density

end
end A270706.Pocket
