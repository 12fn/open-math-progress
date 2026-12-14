import D26
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


noncomputable def scales := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

instance scales_ne : scales.NeBot := by unfold scales;infer_instance

theorem scales_le : scales ≤ atTop := Ultrafilter.of_le _

theorem scales_neg {P : ℕ → Prop} (h : ¬∀ᶠ Y in scales, P Y) :
    ∀ᶠ Y in scales, ¬P Y := Ultrafilter.eventually_not.mpr h

theorem rich_scales {A : ℕ → Finset ℕ} {K : ℕ} {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ Y in scales, Setup (A Y) (Y^100) K Y ∧ c*↑(Y^100:ℕ) ≤ (A Y).card*log Y^2) :
    ∃ k B : ℕ, 0 < k ∧ ∀ q, admissible B q →
      ∀ᶠ Y in scales, 3*q < 4*(fat (A Y) k q).card := by
  obtain ⟨k,hk,hlt⟩ := choose_count hc K
  refine ⟨k,?_⟩
  by_contra he
  have hn : ∀ B, ∃ q, admissible B q ∧
      ∀ᶠ Y in scales, 4*(fat (A Y) k q).card ≤ 3*q := by
    intro B
    by_contra! hh
    apply he
    refine ⟨B,hk,?_⟩
    intro q hq
    by_contra hb
    have h := scales_neg hb
    exact hh q hq h
  obtain ⟨T,hT,hp,ht⟩ := separate hn k
  have h₁ : ∀ᶠ Y in scales, ∀ q ∈ T, 4*(fat (A Y) k q).card ≤ 3*q :=
    (eventually_all_finset T).mpr fun q hq => (ht q hq).2.2
  have h₂ := (eventually_ge_atTop (∏ q ∈ T,q)).filter_mono scales_le
  obtain ⟨Y,⟨s,hc'⟩,hb,hu⟩ := (hs.and (h₁.and h₂)).exists
  have hY : 0 < Y := by have := s.hk;have := s.hy; omega
  have hv : Y^40*(∏ q ∈ T,q) ≤ Y^100 :=
    (Nat.mul_le_mul_left _ hu).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right hY (by decide))
  have h₃ := cap s hc' (T := T)
    (fun q hq => ⟨lt_trans Nat.zero_lt_one (ht q hq).1,(ht q hq).2.1⟩)
    (hT.symm ▸ hk) hv hp (by rw [hT];exact hb)
  rw [hT] at h₃
  exact hlt.not_ge h₃

end A239428.Classes
