import Rate
import Strict
import Finite
open Packed Filter Topology Real

namespace Gasket
noncomputable section

/-- The specified-corner stage-one signature. -/
def base (N : ℕ) : Row := fun k => (entry N (result N) k : ℝ)

lemma of_validate {N : ℕ} (h : validate N (result N) = true) : LC N (base N) := by
  unfold validate at h
  rw [List.all_eq_true] at h
  simp only [List.mem_range,decide_eq_true_eq] at h
  constructor
  · intro k hk
    unfold base
    exact_mod_cast (h k (by omega)).1
  · intro k hk
    unfold base
    exact_mod_cast ((h k (by omega)).2.2 hk).le

theorem verified (N : ℕ) (h : 3 ≤ N) (u : N ≤ 12) :
    validate N (result N) = true ∧ small N (result N) = true := by
  have e : N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 ∨
      N = 10 ∨ N = 11 ∨ N = 12 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨checked3.1,checked3.2.1⟩
  · exact ⟨checked4.1,checked4.2.1⟩
  · exact ⟨checked5.1,checked5.2.1⟩
  · exact ⟨checked6.1,checked6.2.1⟩
  · exact ⟨checked7.1,checked7.2.1⟩
  · exact ⟨checked8.1,checked8.2.1⟩
  · exact ⟨checked9.1,checked9.2.1⟩
  · exact ⟨checked10.1,checked10.2.1⟩
  · exact ⟨checked11.1,checked11.2.1⟩
  · exact ⟨checked12.1,checked12.2.1⟩

lemma base_strict (N : ℕ) (h : 3 ≤ N) (u : N ≤ 12) : Strict N (base N) := by
  have hc := (verified N h u).1
  refine ⟨of_validate hc,?_⟩
  unfold validate at hc
  rw [List.all_eq_true] at hc
  simp only [List.mem_range,decide_eq_true_eq] at hc
  unfold base
  exact_mod_cast (hc 0 (by omega)).2.2 (by omega)

lemma base_small (N : ℕ) (h : 3 ≤ N) (u : N ≤ 12) : spreadRatio N (base N) ≤ 1/4 := by
  have hc := (verified N h u).2
  simp only [small,decide_eq_true_eq] at hc
  have hw := (base_strict N h u).1
  have hp := hw.1 0 (Nat.zero_le _)
  have hq := hw.1 (N-1) (by omega)
  have hg := pos_g hw
  have e : (N-1:ℝ) * base N 1 * base N (N-1) ≤ N * base N 0 * base N N := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ N by omega)]
    unfold base
    exact_mod_cast hc
  unfold spreadRatio
  rw [div_le_iff₀ (by positivity)]
  unfold alpha gamma
  field_simp
  linarith only [e]

theorem quantitative (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 11) (m : ℕ) (hm : 1 ≤ m) :
    upper (d+1) (base (d+1)) (m-1) - lower (d+1) (base (d+1)) (m-1) ≤
    4 * (1/4:ℝ)^(2^(m-1)) / ((d:ℝ)*((d:ℝ)+1)^m) := by
  have e := gap (by omega) (base_strict (d+1) (by omega) (by omega)).1
    (base_small (d+1) (by omega) (by omega)) (m-1)
  simpa [Nat.sub_add_cancel hm] using e

/-- n starts at zero, labelling stages n+1. The inequality uses the paper's m. -/
theorem chang_chen (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 11) :
    let N := d+1
    let v := stages N (base N)
    ∃ z : ℝ, Tendsto (fun n => log (total N (v n)) /
        ((N:ℝ)/2 * ((N:ℝ)^(n+1) + 1))) atTop (𝓝 z) ∧
      ∀ m : ℕ, 1 ≤ m →
      let w := v (m-1)
      (2*log (w 0) + N*log (1+2*(w N / w (N-1)))) / (N:ℝ)^(m+1) < z ∧
      z < (2*log (w 0) + N*log (1+2*(w 1 / w 0))) / (N:ℝ)^(m+1) := by
  have hv := base_strict (d+1) (by omega) (by omega)
  refine ⟨_,converge (by omega) hv.1,?_⟩
  intro m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact strict_sandwich (by omega) hv n

#print axioms chang_chen
#print axioms quantitative
end
end Gasket
