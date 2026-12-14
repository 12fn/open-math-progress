import Profit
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
variable {w : ℕ → ℝ}

lemma first_height (hnp : ¬Perm) (hl : 2 ≤ l) (hx : a L ≤ X) (hx' : 1 < X) :
    ∃ N ≥ L, height X ≤ raised l (N+1) ∧ ∀ i ≥ L, i < N → a i ≤ X := by
  obtain ⟨K,_,ht⟩ := tail_value hnp X
  have hex : ∃ n ≥ L, X < a (n+1) := ⟨max K L,by omega,ht _ (by omega)⟩
  obtain ⟨hn,hg⟩ := Nat.find_spec hex
  refine ⟨_,hn,(height_mono hx' hg.le).trans (raised_bounds hl _).1,fun i hi hi' => ?_⟩
  rcases hi.eq_or_lt with rfl|hlt
  · exact hx
  exact le_of_not_gt fun h => (show i-1 < Nat.find hex by omega).not_ge
    (Nat.find_min' hex ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]⟩)

lemma covered_prefix (hr : Regime l B) (hb : Sealed b D) (hw : CoversProfit l B b w)
    (hl : 3 ≤ L) (hn : L ≤ N) (hS : ∀ i ≥ L,
      B^l < (a i).minFac ∧ B^(l^2) < (a i).minFac ∧ D < (a i).minFac)
    (hp : ∀ i ≥ L, i < N → a i ≤ X) :
    raised l (N+1) ≤ (raised l 0 + lg l + ∑ i ∈ Finset.range L, riseAmt l i) +
      ∑ p ∈ Finset.range (X+1), w p := by
  classical
  let S := (Finset.range N).filter fun i => L ≤ i ∧ 0 < riseAmt l i
  have hs : ∀ i ∈ S, LiftGain l B (a i).minFac i ∧ B^(l^2) < (a i).minFac ∧
      D < (a i).minFac ∧ (a i).minFac ≤ X := by
    intro i hi
    obtain ⟨hN,hi,hgi⟩ := Finset.mem_filter.mp hi
    have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
    obtain ⟨h1,h2,h3⟩ := hS i hi
    exact ⟨⟨by omega,rfl,h1,hgi⟩,h2,h3,(Nat.minFac_le (by omega)).trans
      (hp i hi (Finset.mem_range.mp hN))⟩
  have hc := cover_groups hr (Finset.filter_subset _ _) hs hb hw
  have he : ∑ i ∈ (Finset.range N).filter (fun i => ¬(L ≤ i ∧ 0 < riseAmt l i)), riseAmt l i ≤
      ∑ i ∈ Finset.range L, riseAmt l i := by
    rw [Finset.sum_filter]
    apply le_trans (b := ∑ i ∈ (Finset.range N).filter (fun i => i < L), riseAmt l i)
    · rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      have h : 0 ≤ riseAmt l i := le_max_right _ _
      split_ifs <;> grind
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ => le_max_right _ _)
  have hh := raised_telescope l (N+1)
  rw [Finset.sum_range_succ,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range N)
    (fun i => L ≤ i ∧ 0 < riseAmt l i) (riseAmt l)] at hh
  have ha := riseAmt_bound hr (hl.trans hn) (hS N hn).1
  linarith

def ProfitTest (l B : ℕ) : Prop :=
  ∀ b : ℕ, ∃ C : ℝ, ∀ w, CoversProfit l B b w → ∀ X ≥ 2,
    height X ≤ C + ∑ p ∈ Finset.range (X+1), w p

theorem profit_test (hnp : ¬Perm) (hr : Regime l B) : ProfitTest l B := by
  intro b
  obtain ⟨D,hb⟩ := seal_exists hnp b
  obtain ⟨K,_,ht⟩ := tail hnp (max (B^l) (max (B^(l^2)) D))
  let L := K+3
  let R := raised l 0 + lg l + ∑ i ∈ Finset.range L, riseAmt l i
  refine ⟨max R (height (a L)),fun w hw X hx => ?_⟩
  by_cases hlt : a L ≤ X
  · obtain ⟨N,hn,hg,hp⟩ := first_height hnp hr.1 hlt hx
    apply hg.trans
    refine (covered_prefix hr hb hw (by unfold L; omega : 3 ≤ L) hn ?_ hp).trans
      (add_le_add_left (le_max_left R _) _)
    intro i hi
    unfold L at hi
    have hh := ht i (by omega)
    omega
  exact (height_mono hx (le_of_not_ge hlt)).trans
    ((le_max_right _ _).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun p _ => hw.1 p))))
#print axioms profit_test

def Profitable (l B b p : ℕ) := ∃ x Y, RaisedTest l B b p x Y ∧ 0 < profit l B p Y

open scoped Classical in
noncomputable def profitableSet (l B b X : ℕ) :=
  (Finset.range (X+1)).filter (Profitable l B b)

lemma profit_bound (hl : 2 ≤ l) (hp : p.Prime) (hy : Y ≤ p^l) :
    profit l B p Y ≤ lg (l-1) ∨ Y ≤ 1 := by
  classical
  refine or_iff_not_imp_right.mpr fun hn => ?_
  have hh := height_mono (by omega : 1 < Y) hy
  rw [height_power hp.one_lt (by omega)] at hh
  have hs : 0 ≤ fullSum l B p Y := Finset.sum_nonneg (fun _ _ => fullCost_nonneg _ _ _ _)
  have hb : bonus l ≤ floorBonus l p := by
    unfold floorBonus
    split
    · exact le_rfl
    exact (bonus_bounds hl).2
  unfold profit
  unfold bonus lg at *
  linarith

lemma profitable_cover (hl : 2 ≤ l) (B b : ℕ) :
    CoversProfit l B b (fun p => by classical exact if Profitable l B b p then lg (l-1) else 0) := by
  classical
  constructor
  · intro p
    dsimp only
    split
    · exact Real.log_natCast_nonneg _
    exact le_rfl
  intro p x Y h
  dsimp only
  split
  · have hx := h.target.two_le
    exact (profit_bound hl h.prime h.upper).resolve_right (by omega)
  rename_i hn
  exact le_of_not_gt (fun hh => hn ⟨x,Y,h,hh⟩)

def ProfitCount (l B : ℕ) : Prop :=
  ∀ b : ℕ, ∃ C : ℝ, ∀ X ≥ 2,
    height X ≤ C + (profitableSet l B b X).card * lg (l-1)

theorem ProfitTest.count (h : ProfitTest l B) (hl : 2 ≤ l) : ProfitCount l B := by
  classical
  intro b
  obtain ⟨C,hc⟩ := h b
  refine ⟨C,fun X hx => ?_⟩
  have hh := hc _ (profitable_cover hl B b) X hx
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hh
  exact hh

theorem perm_of_profit (h : ∀ l B : ℕ, 2 ≤ l → 35 ≤ B → ¬ProfitTest l B) : Perm := by
  by_contra hn
  obtain ⟨l,B,hr⟩ := exists_regime hn
  exact h l B hr.1 hr.2.1 (profit_test hn hr)
#print axioms ProfitTest.count
#print axioms perm_of_profit
