import Compress
namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

theorem coeff_next (A i : ℕ) : coeff A (i+1) = coeff (A/128) i := by
  rw [coeff,coeff,Nat.mul_succ,add_comm (7*i),pow_add,Nat.div_div_eq_div_mul]
  rfl

theorem carry (K c : ℕ) (f : ℕ → ℕ) (he : A=c+encode 7 K f) :
    (∑ i ∈ range K, coeff A i) ≤ c+∑ i ∈ range K, f i ∧
    ((∑ i ∈ range K, coeff A i) = c+∑ i ∈ range K, f i →
      ∀ i<K, coeff A i = (if i=0 then c else 0)+f i) := by
  induction K generalizing A c f with
  | zero => simp
  | succ K ih =>
    let g := fun i => f (i+1)
    have ha : A = (c+f 0)+128*encode 7 K g := by rw [he,encode_step,← add_assoc];rfl
    have hd : A/128 = (c+f 0)/128 + encode 7 K g := by
      rw [ha,Nat.add_mul_div_left _ _ (by decide)]
    have h₀ : coeff A 0 = (c+f 0)%128 := by simp [coeff,ha]
    obtain ⟨hl,hh⟩ := ih _ g hd
    rw [sum_range_succ',sum_range_succ']
    simp_rw [coeff_next]
    unfold g at hl hh
    refine ⟨by omega, fun h => ?_⟩
    have hc : (c+f 0)/128=0 := by omega
    specialize hh (by omega)
    rintro (_|i) hi
    · simp;omega
    simp [coeff_next,hh i (by omega),hc]

theorem total_digits (he : A=encode 7 K f)
    (h : (∑ i ∈ range K, f i) ≤ ∑ i ∈ range K, coeff A i) :
    ∀ i<K, coeff A i = f i := by
  obtain ⟨hl,hh⟩ := carry K 0 f (show A=0+encode 7 K f by rwa [zero_add])
  simpa using hh (by omega)

end
end A262954.Pack
