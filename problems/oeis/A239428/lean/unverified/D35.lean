import D34
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem gates (h : ¬ Sift.Runs) :
    ∃ (K : ℕ) (c : ℝ) (A : ℕ → Finset ℕ), 0 < c ∧ ∀ᶠ Y in scales,
      Setup (A Y) (Y^100) K Y ∧ c*↑(Y^100:ℕ) ≤ (A Y).card*log Y^2 ∧
      A Y ⊆ good (Y^100) (2*Y^100) := by
  unfold Sift.Runs at h
  push Not at h
  obtain ⟨H,hh⟩ := h
  have hp : 0 < H := by
    obtain ⟨i,hi,hn⟩ := hh 4
    by_contra! h
    rw [show i=0 by omega] at hn
    exact hn (by decide)
  let K := 2*H+8
  let c : ℝ := 1/(40000*(H:ℝ))
  let P (Y : ℕ) (A : Finset ℕ) := Setup A (Y^100) K Y ∧
    c*↑(Y^100:ℕ) ≤ A.card*log Y^2 ∧ A ⊆ good (Y^100) (2*Y^100)
  refine ⟨K,c,fun Y => Classical.epsilon (P Y),by unfold c;positivity,?_⟩
  have he := (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually enter_many
  apply Filter.Eventually.filter_mono scales_le
  filter_upwards [he,eventually_ge_atTop K] with Y hY hK
  apply Classical.epsilon_spec (p := P Y)
  obtain ⟨A,ha,hs,hc⟩ := gate_set hh hp hK rfl hY
  have hy : 0 < Y := by unfold K at hK; omega
  refine ⟨A,⟨by unfold K;omega,hK,Nat.pow_le_pow_right hy (by decide),?_,hs⟩,hc,ha⟩
  intro x hx
  have := mem_Ioc.mp (mem_filter.mp (ha hx)).1
  exact mem_range.mpr (by omega)

theorem threshold {K k : ℕ} {c : ℝ} (hc : 0 < c) :
    ∃ L : ℕ, K ≤ L ∧ 8192*(k:ℝ) ≤ L*(c*factor K) := by
  have := factor_pos K
  obtain ⟨b,hb⟩ := exists_nat_gt (8192*(k:ℝ)/(c*factor K))
  exact ⟨max K b,le_max_left ..,(div_le_iff₀ (by positivity)).mp
    (hb.le.trans (by exact_mod_cast le_max_right K b))⟩

end A239428.Classes
