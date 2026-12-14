import R2t
open OMA.S_oeis_a262954
namespace A262954

namespace Moment
open Finset
noncomputable section
open scoped Classical

def tuples (k : ℕ) (S : Finset ℕ) := Fintype.piFinset (fun _ : Fin k => S)

theorem tuples_card (k : ℕ) (S : Finset ℕ) : (tuples k S).card = S.card^k := by
  simp [tuples,Fintype.card_piFinset]

theorem tuples_mem {k : ℕ} {S : Finset ℕ} {q : Fin k → ℕ} :
    q ∈ tuples k S ↔ ∀ i, q i ∈ S := Fintype.mem_piFinset

theorem band_size {S : Finset ℕ} {B V : ℕ} (hs : ∀ q ∈ S, 0 < q)
    (hb : ∀ q ∈ S, height q ≤ B) (hv : ∀ d ≤ B^4, (Nat.divisors d).card ≤ V) :
    S.card ≤ B*V := by
  have hh : S ⊆ (Icc 1 B).biUnion (fun t => (t^4).divisors) := by
    intro q hq
    obtain ⟨hp,hd⟩ := height_spec (hs q hq)
    exact mem_biUnion.mpr ⟨height q,mem_Icc.mpr ⟨hp,hb q hq⟩,
      Nat.mem_divisors.mpr ⟨hd,(pow_pos hp _).ne'⟩⟩
  apply ((card_le_card hh).trans card_biUnion_le).trans
  apply le_trans (b:=∑ _t ∈ Icc 1 B, V)
  · exact sum_le_sum fun _ h => hv _ (Nat.pow_le_pow_left (mem_Icc.mp h).2 4)
  · simp

theorem paired_size {S : Finset ℕ} {B V r : ℕ} (hs : ∀ q ∈ S, 0 < q)
    (hb : ∀ q ∈ S, height q ≤ B) (hv : ∀ d ≤ (B^r)^12, (Nat.divisors d).card ≤ V) :
    #{q ∈ tuples (2*r) S | paired univ q} ≤ B^r*V^(2*r) := by
  have hh : {q ∈ tuples (2*r) S | paired univ q} ⊆
      (Icc 1 (B^r)).biUnion (fun t => tuples (2*r) (t^12).divisors) := by
    intro q hq
    obtain ⟨hq,hp⟩ := mem_filter.mp hq
    have h := tuples_mem.mp hq
    obtain ⟨t,ht,hd⟩ := paired_cover (r:=r) (by simp : (univ : Finset (Fin (2*r))).card = _)
      (fun i _ => hs _ (h i)) (fun i _ => hb _ (h i)) hp
    have h₀ : 0 < t := (mem_Icc.mp ht).1
    exact mem_biUnion.mpr ⟨t,ht,tuples_mem.mpr fun i =>
      Nat.mem_divisors.mpr ⟨hd i (mem_univ _),(pow_pos h₀ _).ne'⟩⟩
  apply ((card_le_card hh).trans card_biUnion_le).trans
  apply le_trans (b:=∑ _t ∈ Icc 1 (B^r), V^(2*r))
  · apply sum_le_sum
    intro t h
    rw [tuples_card]
    exact Nat.pow_le_pow_left (hv _ (Nat.pow_le_pow_left (mem_Icc.mp h).2 12)) _
  · simp

def band (H : ℕ) (S : Finset ℕ) (n : ℕ) := ∑ q ∈ S, mass H q n

theorem band_expand (H k : ℕ) (S : Finset ℕ) (n : ℕ) :
    band H S n ^ k = ∑ q ∈ tuples k S, term univ H q n := by
  simpa only [band,tuples,term,prod_const,card_univ,Fintype.card_fin] using
    (prod_univ_sum (fun _ : Fin k => S) (fun _ q => mass H q n))


theorem term_max {H k : ℕ} {S : Finset ℕ} {M : ℝ} (hm : ∀ d ∈ S, ∀ n, |mass H d n| ≤ M)
    {q : Fin k → ℕ} (hq : q ∈ tuples k S) (n : ℕ) : term univ H q n ≤ M^k := by
  apply (le_abs_self _).trans
  rw [term,Finset.abs_prod]
  apply le_trans (b:= ∏ _i : Fin k, M)
  · exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hm _ (tuples_mem.mp hq i) _
  · simp

theorem band_moment {H N r Q B V : ℕ} {S : Finset ℕ} {M : ℝ} (hm₀ : 0 ≤ M)
    (hm : ∀ d ∈ S, ∀ n, |mass H d n| ≤ M)
    (hs : S ⊆ Icc 1 Q) (hb : ∀ q ∈ S, height q ≤ B)
    (hv : ∀ d ≤ B^4, (Nat.divisors d).card ≤ V)
    (hw : ∀ d ≤ (B^r)^12, (Nat.divisors d).card ≤ V) :
    (∑ n ∈ range N, band H S n ^ (2*r)) ≤
      ((B:ℝ)^r*V^(2*r)*N + (B*V:ℝ)^(2*r)*Q^(2*r))*M^(2*r) := by
  have h₀ : ∀ q ∈ S, 0 < q := fun _ h => (mem_Icc.mp (hs h)).1
  let A := {q ∈ tuples (2*r) S | paired univ q}
  have h₁ : A.card ≤ B^r*V^(2*r) := paired_size h₀ hb hw
  have h₂ : (tuples (2*r) S).card ≤ (B*V)^(2*r) := by
    rw [tuples_card]; exact Nat.pow_le_pow_left (band_size h₀ hb hv) _
  simp_rw [band_expand]
  rw [sum_comm]
  apply le_trans (b := ∑ q ∈ tuples (2*r) S,
    ((if paired univ q then (N:ℝ) else 0) + (Q:ℝ)^(2*r))*M^(2*r))
  · refine sum_le_sum fun q hq => ?_
    split
    · apply le_trans (sum_le_sum (s:=range N) fun n _ => term_max hm hq n)
      rw [sum_const,nsmul_eq_mul,card_range]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · rename_i hp
      rw [zero_add]
      apply (term_segment (fun i _ => h₀ _ (tuples_mem.mp hq i)) hp H N
        (by positivity) (term_max hm hq)).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : (∏ i, q i) ≤ ∏ _i : Fin (2*r), Q :=
        prod_le_prod' fun i _ => (mem_Icc.mp (hs (tuples_mem.mp hq i))).2
      simp at h
      exact_mod_cast h
  rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh : (A.card:ℝ) ≤ (B:ℝ)^r*V^(2*r) := by exact_mod_cast h₁
  have hh' : ((tuples (2*r) S).card:ℝ) ≤ (B*V:ℝ)^(2*r) := by exact_mod_cast h₂
  exact add_le_add (mul_le_mul_of_nonneg_right hh (by positivity))
    (mul_le_mul_of_nonneg_right hh' (by positivity))

end
end Moment
end A262954
