import BoxSlope4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
variable [Fact p.Prime] {Y : ℕ}

lemma box_gap (hK : K<p) (hY : 2≤Y) (hX : Y≤2*K^2)
    (h₀ : 4999*K^2 ≤ 10000* #(targets p K))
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
  have ht := cost_total hA hK h₁
  have h₂ : (4999:ℝ)*K^2 ≤ 10000* #(targets p K) := by exact_mod_cast h₀
  have hk : 0<K := by by_contra! hn; have he : K=0 := (by omega);simp [he] at hX;omega
  have hk' : 0<(K:ℝ)^2 := by positivity
  have hu := mul_le_mul_of_nonneg_left h₂ hA.le
  have hv := mul_le_mul_of_nonneg_left hh (mul_nonneg hA.le hk'.le)
  have he : (4999/10000)*(log Y-29) ≤
      (log Y-29)*log (log ((2*K^2:ℕ):ℝ)/(log Y-29))+648 := by
    apply le_of_mul_le_mul_left _ hk'
    linarith only [ht,hu,hv]
  linarith only [he,slope hA hB]

lemma exists_eligible (hp : p%4=3) (hl : side p<p) : (eligible p (side p)).Nonempty := by
  by_contra! h
  have hu := cover hl
  have hz : targets p (side p)=∅ := by simpa [h] using hu
  have ht := target_lower hp hl
  rw [hz,card_empty] at ht
  nlinarith [side_pos p]


end FourSquareRefinement.Boxes
