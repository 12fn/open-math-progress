import D33
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

theorem class_mass {r M : ℕ} (s : Block A N K L Y k q c R) (hc : 0 < c)
    (ha : A ⊆ good N (2*N)) (hr : r < q) (hm : 3*q < 4*(fat A k q).card)
    (hs : 320*(k:ℝ)^2*M*log Y^4 ≤ c^2*N) :
    c^2 * factor L^2 * N ≤ 768*(k:ℝ)^2*q*(bucket (high N M) q r).card := by
  let W := factor L^2*log Y^4
  let P := fun t => t%q=r ∧ loss R L Y t ≤ 1/2
  have hw : 0 ≤ W := by unfold W;positivity
  have h₁ := upper_pairs (M := M) (P := P) (r := r) (q := q) hw ha
    (fun n hn => hn.1) (fun n hn => fiber_bound s.hk s.hl s.hly s.hn s.ha s.hr hn.2)
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (pair_many s hr hm)) hw
  push_cast at h₂
  have hu : (q:ℝ) ≤ N := by
    exact_mod_cast s.hv.trans ((Nat.le_self_pow (by decide : 80 ≠ 0) Y).trans s.hn)
  have hq := s.hq
  have hn : (0:ℝ) < N := (show (0:ℝ) < q by positivity).trans_le hu
  have h₃ : ((segment N q r).card:ℝ)*q ≤ 5*N := by
    exact_mod_cast segment_card (show q ≤ N by exact_mod_cast hu) r
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s.hc 2)
    (sq_nonneg (factor L))
  have h₅ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 16*(k:ℝ)^2*q)
  have h₆ := mul_le_mul_of_nonneg_right h₃
    (by positivity : (0:ℝ) ≤ (k:ℝ)^2*M*W)
  have h₇ := mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ N*factor L^2)
  unfold W P at *
  apply le_of_mul_le_mul_right _ hn
  linarith only [h₂,h₄,h₅,h₆,h₇]

end A239428.Classes
