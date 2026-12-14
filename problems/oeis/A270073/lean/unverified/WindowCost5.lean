import SupplyUse5
namespace FourSquareRefinement.Window
open Finset Boxes Real
variable {p q K Y : ℕ}
lemma cover (p K : ℕ) [Fact p.Prime] :
    outliers p K ⊆ (eligible p K).biUnion (fun q => captures q K) := by
  rintro ⟨x,y⟩ hz
  obtain ⟨hh,h⟩ := mem_filter.mp hz
  have ht : ¬IsSquare ((x^2+y^2:ℤ):ZMod p) := h
  obtain ⟨q,hq,hd⟩ := Sieve.normFactor x y ht
  have ha : 0<x ∧ x≤K := mem_Ioc.mp (mem_product.mp hh).1
  have hb : 0<y ∧ y≤K := mem_Ioc.mp (mem_product.mp hh).2
  have hl : q≤2*K^2 := by
    have he := Int.le_of_dvd (show 0<x^2+y^2 by nlinarith [ha.1]) hd
    exact_mod_cast (show (q:ℤ)≤2*(K:ℤ)^2 by nlinarith [ha.1,ha.2,hb.1,hb.2])
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  exact mem_biUnion.mpr ⟨q,eligible_spec.mpr ⟨hq,hl⟩,mem_filter.mpr ⟨hh,hd⟩⟩


lemma cost_all [Fact p.Prime] {A : ℝ} (hA : 0<A) (hK : K<p)
    (h : ∀ q ∈ eligible p K, A≤log q) :
    A* #(outliers p K) ≤ A*(K:ℝ)^2*(∑ q ∈ eligible p K, 2/(q:ℝ))+648*K^2 := by
  have hh : #(outliers p K) ≤ ∑ q ∈ eligible p K, #(captures q K) :=
    (card_le_card (cover p K)).trans card_biUnion_le
  have hu : (#(outliers p K):ℝ) ≤ ∑ q ∈ eligible p K, (#(captures q K):ℝ) := by exact_mod_cast hh
  have hv := mul_le_mul_of_nonneg_left hu hA.le
  rw [mul_sum] at hv
  have ht := hv.trans (sum_le_sum (fun q hq => cost_point hA hq (h q hq)))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at ht
  have h₁ := theta (N:=2*K^2) (s:=eligible p K)
    (fun q hq => ⟨(eligible_spec.mp hq).1.1,(eligible_spec.mp hq).2⟩)
  have h₂ := cost_sum (N:=2*K) (s:=eligible p K)
    (fun q hq => ⟨(eligible_spec.mp hq).1.1,by nlinarith [(eligible_spec.mp hq).2]⟩)
  push_cast at h₁ h₂
  linarith only [ht,h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) K)]


variable [Fact p.Prime]
lemma final_gap (hK : K<p) (hY : 2≤Y) (hX : Y≤2*K^2)
    (h₀ : 4999*K^2 ≤ 10000* #(outliers p K))
    (h : ∀ q ∈ eligible p K, Y<q) :
    log Y ≤ 607/1000*log ((2*K^2:ℕ):ℝ)+677 := by
  have hB := log_pos (show (1:ℝ)<((2*K^2:ℕ):ℝ) by exact_mod_cast (show 1<2*K^2 by omega))
  by_cases hA : 0<log Y-29
  case neg => linarith
  have hh := Sieve.reciprocals (s:=eligible p K) hY hX hA (fun q hq =>
    ⟨(eligible_spec.mp hq).1.1,(eligible_spec.mp hq).1.2.1,h q hq,(eligible_spec.mp hq).2⟩)
  have h₁ : ∀ q ∈ eligible p K, log Y-29 ≤ log q := by
    intro q hq
    have ht := log_le_log (show 0<(Y:ℝ) by exact_mod_cast (show 0<Y by omega))
      (show (Y:ℝ)≤q by exact_mod_cast (h q hq).le)
    linarith
  have ht := cost_all hA hK h₁
  have h₂ : (4999:ℝ)*K^2 ≤ 10000* #(outliers p K) := by exact_mod_cast h₀
  have hk : 0<K := by by_contra! hn; have he : K=0 := (by omega);simp [he] at hX;omega
  have hk' : 0<(K:ℝ)^2 := by positivity
  have hu := mul_le_mul_of_nonneg_left h₂ hA.le
  have hv := mul_le_mul_of_nonneg_left hh (mul_nonneg hA.le hk'.le)
  have he : (4999/10000)*(log Y-29) ≤
      (log Y-29)*log (log ((2*K^2:ℕ):ℝ)/(log Y-29))+648 := by
    apply le_of_mul_le_mul_left _ hk'
    linarith only [ht,hu,hv]
  linarith only [he,slope hA hB]

end FourSquareRefinement.Window
