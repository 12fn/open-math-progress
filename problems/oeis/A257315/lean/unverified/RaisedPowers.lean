import RaisedGroup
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

lemma height_reflect (hy : 1 < y) (h : height x < height y) : x < y :=
  lt_of_not_ge fun he => h.not_ge (height_mono hy he)

lemma LiftGap.bounds (h : LiftGap l B p i j) (hr : Regime l B) :
    p < a (j+1) ∧ a (j+1) ≤ p^l ∧
    fullSum l B p (a (j+1)) < height (a (j+1)) - (height p + bonus l) ∧
    fullSum l B p (a (j+1)) < lg (l-1) := by
  have hl := hr.1
  have h1 := h.first.floor hr
  have h2 := h.last.size hr
  have h3 := h.last.fact.2.2.trans_lt h2.1
  have hh := height_mono (h.last.fact.1.one_lt.trans h3) h2.2
  rw [height_power h.last.fact.1.one_lt (by omega)] at hh
  refine ⟨h3,h2.2,h.cost.trans_le (sub_le_sub_left h1 _),?_⟩
  unfold bonus lg at *
  linarith [h.cost]

lemma LiftGap.rough (h : LiftGap l B p i j) (hr : Regime l B)
    (hc : LiftBill p (a (j+1)) c) :
    height (p*c) + height p < height (max B c.minFac) + lg l + height (a (j+1)) := by
  have hh := (hc.single l B).trans_lt (h.bounds hr).2.2.1
  unfold roughCost at hh
  linarith

lemma LiftGap.all_power (h : LiftGap l B p i j) (hr : Regime l B)
    (hc : LiftBill p (a (j+1)) c) : p*c < (max B c.minFac)^(l^2) := by
  have hb := hr.2.1
  have hl := hr.1
  have ht : 1 < max B c.minFac := by omega
  have hle := (hc.single l B).trans_lt (h.bounds hr).2.2.2
  unfold roughCost bonus at hle
  apply height_reflect (one_lt_pow₀ ht (by positivity : l^2 ≠ 0))
  rw [height_power ht (by nlinarith),Nat.cast_pow,Real.log_pow]
  unfold lg at *
  norm_num
  linarith

lemma LiftGap.remove_B (h : LiftGap l B p i j) (hr : Regime l B)
    (hg : B^(l^2) < p) (hc : LiftBill p (a (j+1)) c) : max B c.minFac = c.minFac := by
  apply max_eq_right
  by_contra! hlt
  have hh := h.all_power hr hc
  rw [max_eq_left hlt.le] at hh
  exact hh.not_ge (hg.le.trans (Nat.le_mul_of_pos_right _ (by have := hc.1; omega)))

lemma LiftGap.pay_total (h : LiftGap l B p i j) (hr : Regime l B)
    (hn : ¬(a i).Prime) :
    p^2 < a (j+1) ∧ hitTotal l B p ≤ fullSum l B p (a (j+1)) ∧
    fullSum l B p (a (j+1)) < Real.log l - Real.log 2 := by
  have hx := (a_odd_and_ge_35 (by have := h.first.time; omega : 2 ≤ i)).2
  have h2 : p^2 ≤ a i := by rw [← h.first.factor]; exact Nat.minFac_sq_le_self (by omega) hn
  have h3 : a i ≤ a j := by
    rcases h.order.eq_or_lt with he|hlt
    · rw [he]
    exact (h.first.size hr).1.le.trans (later_ge (by have := h.first.time; omega : 2 ≤ i)
      hlt h.first.fact.1 h.first.fact.2.1 h.last.fact.2.1)
  have hg := (h2.trans h3).trans_lt (h.last.size hr).1
  refine ⟨hg,fullSum_hit hg.le l B,?_⟩
  have hl := hr.1
  have hp := h.first.fact.1.one_lt
  have hb := height_mono (one_lt_pow₀ hp (by decide : 2 ≠ 0)) h2
  have ht := height_mono (hp.trans (h.bounds hr).1) (h.last.size hr).2
  rw [height_power hp (by omega),Nat.cast_ofNat] at hb
  rw [height_power hp (by omega)] at ht
  have hh := h.cost
  rw [raised_composite hn] at hh
  linarith
#print axioms LiftGap.pay_total

lemma LiftGap.old_gap (h : LiftGap l B p i j) (hr : Regime l B)
    (hn : ¬(a i).Prime) : Underpaid l B p := by
  have hj : ¬(a j).Prime := by
    intro hpr
    have he := hpr.minFac_eq.symm.trans h.last.factor
    have hi := h.first.time
    rcases h.order.eq_or_lt with hh|hh
    · exact hn (by rwa [hh])
    have hle := later_ge (by omega : 2 ≤ i) hh h.first.fact.1 h.first.fact.2.1 h.last.fact.2.1
    exact ((h.first.fact.2.2.trans_lt (h.first.size hr).1).trans_le hle).ne he.symm
  have hgain (k) (hk : LiftGain l B p k) (hn : ¬(a k).Prime) : MajorGain p k := by
    have hh := (hk.change hr).1
    rw [raised_composite hn] at hh
    have h1 := (a_odd_and_ge_35 (by have := hk.time; omega : 2 ≤ k+1)).2
    have h2 := height_mono (by omega : 1 < a (k+1)) (adjusted_bounds
      (by have := hk.time; omega : 3 ≤ k+1)).1
    refine ⟨hk.time,?_,hn,hk.factor⟩
    rw [gain,adjusted_eq hn]
    exact lt_max_of_lt_left (sub_pos.mpr (hh.trans_le h2))
  have hc := h.cost
  rw [raised_composite hn] at hc
  exact ⟨i,j,hgain i h.first hn,hgain j h.last hj,h.order,
    (h.pay_total hr hn).2.1.trans_lt hc⟩

lemma LiftGap.composite_power (h : LiftGap l B p i j) (hr : Regime l B)
    (hg : B^(l^2) < p) (hn : ¬(a i).Prime)
    (hc : LiftBill p (a (j+1)) c) : (p*c)^(2*(l-1)) < c.minFac^(l^3) := by
  have hl := hr.1
  have ht := h.first.fact.1.one_lt.trans_le
    (Nat.le_mul_of_pos_right p (by have := hc.1; omega : 0 < c))
  have hs := (Nat.minFac_prime (by have := hc.1; omega : c ≠ 1)).one_lt
  have hh := (hc.single l B).trans_lt (h.pay_total hr hn).2.2
  unfold roughCost bonus at hh
  rw [h.remove_B hr hg hc] at hh
  apply height_reflect (one_lt_pow₀ hs (by positivity : l^3 ≠ 0))
  rw [height_power ht (by omega),height_power hs (by exact Nat.one_le_pow _ _ (by omega)),
    Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by exact_mod_cast (by omega : l-1 ≠ 0)),
    Nat.cast_pow,Real.log_pow]
  norm_num
  unfold lg at hh
  linarith

lemma LiftGap.below_power (h : LiftGap l B p i j) (hr : Regime l B)
    (hg : B^(l^2) < p) (hy : a (j+1) < p^2)
    (hc : LiftBill p (a (j+1)) c) : p*c < c.minFac^(2*l) := by
  have hl := hr.1
  have hs := (Nat.minFac_prime (by have := hc.1; omega : c ≠ 1)).one_lt
  have hh := h.rough hr hc
  rw [h.remove_B hr hg hc] at hh
  have hu := height_mono (h.first.fact.1.one_lt.trans (h.bounds hr).1) hy.le
  rw [height_power h.first.fact.1.one_lt (by decide),Nat.cast_ofNat] at hu
  apply height_reflect (one_lt_pow₀ hs (by omega : 2*l ≠ 0))
  rw [height_power hs (by omega),Nat.cast_mul,Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by positivity)]
  unfold lg at hh
  linarith
#print axioms LiftGap.composite_power
#print axioms LiftGap.below_power
