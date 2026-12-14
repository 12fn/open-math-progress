import BareCount
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}

lemma eventual_regimes (hnp : ¬Perm) :
    ∃ B ≥ 35, ∃ L ≥ 3, ∀ l ≥ L, Regime l B := by
  obtain ⟨k,hk,hc⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hc hnp
  refine ⟨max 35 B,by omega,2*k+1,by omega,fun l hl => ⟨by omega,by omega,?_,?_⟩⟩
  · intro x hx
    have hh := hB x (by omega)
    have he : x^k ≤ x^l := Nat.pow_le_pow_right (by omega) (by omega)
    exact ⟨hh.1.trans he,fun i hi q hp hd hq => (hh.2 i hi q hp hd hq).trans he⟩
  intro x hx i hi q hp hd hq
  have hh := (hB _ ((show B ≤ x by omega).trans
    (Nat.le_self_pow (by omega : 2*l ≠ 0) x))).2 _ hi _ hp hd hq
  apply hh.trans
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by nlinarith)

structure ArithmeticTests (l B : ℕ) : Prop where
  bare : BareCount l
  count : ProfitCount l B
  total : ProfitTest l B
  raised : RaisedTests l B
  weighted : ∀ M, ∃ p > M, GainTest l B p
  arcs : ArcTest l B
  holes : EveryHole l
  families : ∀ b M : ℕ, ∃ A ≥ M, ∃ S X Y, ValueFamily l A b S X Y
  triples : RiseTest l
  dual : DualTest l
  short : ¬ShortSupply l
  links : LinkFamilies l
  traces : LinkTest l
  cubic : CubeWindows l

lemma arithmetic_tests (hnp : ¬Perm) (hr : Regime l B) : ArithmeticTests l B := by
  have h := profit_test hnp hr
  have hc := h.count hr.1
  have ht : DualTest l := combined_cross hnp hr
  exact ⟨hc.bare,hc,h,raised_tests hnp hr,gain_test hnp hr,arc_test hnp hr,
    every_hole hnp hr,value_family hnp hr,rise_test hnp hr,ht,ht.supply hr.1,
    link_families hnp hr,hr.link_test hnp,hr.cube_windows hnp⟩

def SlowTests (k : ℕ) : Prop :=
  HoleTest k ∧ ProductTest k ∧ WideTracks k ∧
    ((OneCut k ∧ ThreeRays k ∧ CommonRegions k) ∨
      (ManySweeps k ∧ ∀ d, GradedCuts k d))

lemma slow_tests (hnp : ¬Perm) (hs : SlowJoint) (hk : 4 ≤ k) : SlowTests k := by
  have h : (OneCut k ∧ ThreeRays k ∧ CommonRegions k) ∨
      (ManySweeps k ∧ ∀ d, GradedCuts k d) := by
    by_cases hf : RareFalls k
    · have hh := hf.common hs hk hnp
      exact .inl ⟨hf.one hs hk hnp,hh.three hnp,hh⟩
    exact .inr ⟨many_sweeps hs hk hf,hs.graded hk hf⟩
  exact ⟨h.elim (fun h => h.1.holes) (fun h => (h.2 1).holes),product_test hs hk,
    hs.tracks hnp hk,h⟩

theorem simultaneous_obstructions (hnp : ¬Perm) :
    (∃ B ≥ 35, ∃ L ≥ 3, ∀ l ≥ L, ArithmeticTests l B) ∧
      (ControlFailure ∨ ∀ k ≥ 4, SlowTests k) := by
  obtain ⟨B,hb,L,hl,h⟩ := eventual_regimes hnp
  refine ⟨⟨B,hb,L,hl,fun l hv => arithmetic_tests hnp (h l hv)⟩,?_⟩
  by_cases hs : SlowJoint
  · exact .inr fun _ hk => slow_tests hnp hs hk
  exact .inl (high_of_fast hnp hs)

theorem perm_of_test_failures
    (hh : ∀ B ≥ 35, ∀ L ≥ 3, ∃ l ≥ L, ¬ArithmeticTests l B) : Perm := by
  by_contra hn
  obtain ⟨B,hb,L,hl,h⟩ := (simultaneous_obstructions hn).1
  obtain ⟨l,hv,hf⟩ := hh B hb L hl
  exact hf (h l hv)
#print axioms simultaneous_obstructions
#print axioms perm_of_test_failures
