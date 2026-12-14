import RankSpace
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Profile

variable {b n N i : ℕ} {E : Finset ℕ}

theorem eligible_scaled {x : ℕ} (hi : i ∈ E) (hx : 46 ≤ x)
    (he : (X b:ℚ)*scale (x+1) ≤ (g i:ℚ)) : Fine.eligible E b x i := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 23 ≤ x)
  rw [scale,show 23+u+1-24=u by omega,div_pow,←mul_div_assoc] at he
  have hh := (div_le_iff₀ (by positivity)).mp he
  have hu : X b * 20^u ≤ g i * 21^u := by exact_mod_cast hh
  refine ⟨hi,?_⟩
  rw [pow_add,pow_add]
  linarith only [Nat.mul_le_mul_left (20^23*21^23) hu]

theorem low_label (h : Cycle b n) (w : Sparse E b n N) (hi : i ∈ bucket E (b+1) n) :
    (g i:ℚ) ≤ X b * scale 46 := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_bucket.mp hi
  have hv := (h.size hl hr.le).1
  have hh := Nat.gcd_le_left (X i) (Nat.pos_of_ne_zero (h.mid i hl hr))
  change g i ≤ a i at hh
  have h₁ : denom i ≠ 1 := by
    have he := denom_eq i
    intro hu;rw [hu,one_mul] at he;omega
  have h₃ : 3 ≤ denom i := by have := denom_mod_two i;omega
  have hq := Nat.mul_le_mul_right (g i) h₃
  rw [←denom_eq] at hq
  have ht : X i ≤ X b + expense E b n := by unfold X expense;omega
  have hd := Fine.ratio_small w.cost (by have := w.long;omega)
  have hx : 3000 * g i ≤ 1001 * X b := by omega
  have hz : (3000:ℚ) * g i ≤ 1001 * X b := by exact_mod_cast hx
  have hy : (1001:ℚ)/3000 ≤ scale 46 := by norm_num [scale]
  linarith only [hz,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℚ) (X b))]


theorem label_exists {H : ℕ} (hi : i ∈ E) (hl : (g i:ℚ) ≤ X b * scale 46)
    (hh : 46 ≤ H) (hv : (X b:ℚ)*scale (H+1) ≤ g i) :
    ∃ x, 46 ≤ x ∧ x ≤ H ∧ Fine.eligible E b x i ∧ (g i:ℚ) ≤ X b * scale x := by
  induction H,hh using Nat.le_induction with
  | base => exact ⟨46,le_rfl,le_rfl,eligible_scaled hi le_rfl hv,hl⟩
  | succ H hH ih =>
    rcases le_total ((X b:ℚ)*scale (H+1)) (g i) with he|he
    · obtain ⟨x,h₁,h₂,h₃,h₄⟩ := ih he
      exact ⟨x,h₁,by omega,h₃,h₄⟩
    · exact ⟨H+1,by omega,le_rfl,eligible_scaled hi (by omega) hv,he⟩

def substantial (b N i : ℕ) := (X b:ℚ)*scale (N/5+1) ≤ g i
instance (b N i : ℕ) : Decidable (substantial b N i) := by unfold substantial;infer_instance

theorem large_sum (h : Cycle b n) (w : Sparse E b n N) :
    100 * (∑ i ∈ bucket E (b+1) n with substantial b N i, g i) < 98 * X b := by
  let S := (bucket E (b+1) n).filter (substantial b N)
  have hp : ∀ i ∈ S, ∃ x, 46 ≤ x ∧ x ≤ N/5 ∧ Fine.eligible E b x i ∧
      (g i:ℚ) ≤ X b * scale x := by
    intro i hi
    obtain ⟨he,hg⟩ := mem_filter.mp hi
    exact label_exists (mem_bucket.mp he).2 (low_label h w he) (by have := w.long;omega) hg
  choose! x hx using hp
  exact core_bound h w (S:=S) (x:=x) (filter_subset _ _)
    (fun i hi => (hx i hi).1)
    (fun i hi => (hx i hi).2.1)
    (fun i hi => (hx i hi).2.2.1)
    (fun i hi => (hx i hi).2.2.2)

end ZeroSpacing.Profile

