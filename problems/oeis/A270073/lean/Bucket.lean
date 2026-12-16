import Chart
namespace FourSquareRefinement.Sieve
open Finset

def bucket (p i : ℕ) :=
  (Nat.primesLE (2*p/2^i)).filter fun q => 2*p < q*2^(i+1)

lemma locate {p q s : ℕ} (hq : q.Prime) (hl : q ≤ 2*p) (hu : 2*p < q*2^s) :
    ∃ i ∈ range s, q ∈ bucket p i := by
  induction s with
  | zero => simp at hu; omega
  | succ s ih =>
    by_cases h : 2*p < q*2^s
    · obtain ⟨i,hi,hq'⟩ := ih h
      exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),hq'⟩
    exact ⟨s,mem_range.mpr (by omega),mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr (le_of_not_gt h),hq⟩,hu⟩⟩

variable {p : ℕ} [Fact p.Prime]

lemma covered {s : ℕ} (h : ∀ q, Eligible p q → 2*p < q*2^s) :
    bad p ⊆ (range s).biUnion (fun i =>
      (bucket p i).biUnion (fun q => chart p q (2^(i+1)))) := by
  intro v hv
  obtain ⟨x,y,hl,hx,hy,hs⟩ := smallDir hv
  obtain ⟨q,hq,hd⟩ := normFactor x y hs
  obtain ⟨hp,hu,hn⟩ := hq
  have h₁ : 0 < x^2+y^2 := by
    by_contra! he
    have hz : x^2+y^2=0 := le_antisymm he (by positivity)
    exact hs ⟨0,by simp [hz]⟩
  have h₂ := Int.le_of_dvd h₁ hd
  obtain ⟨i,hi,hq'⟩ := locate hp (by omega) (h q ⟨hp,hu,hn⟩)
  obtain ⟨b,c,e,hX,hY,he⟩ := decompose hp (generator_eq hu) hd
  have ht : (2:ℤ)*p<(q:ℤ)*2^(i+1) := by exact_mod_cast (mem_filter.mp hq').2
  have h₃ : c^2+e^2 < ((2^(i+1):ℕ):ℤ) := by
    push_cast
    apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg q)
    rw [← he]; exact hl.trans ht
  refine mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨q,hq',mem_image.mpr
    ⟨(b,c,e),mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨interval_mem (by dsimp; nlinarith [sq_nonneg e]),interval_mem (by dsimp; nlinarith [sq_nonneg c])⟩⟩,?_⟩⟩⟩
  dsimp only
  rw [← hX,← hY,hx,mul_div_cancel_right₀ _ hy]

end FourSquareRefinement.Sieve
