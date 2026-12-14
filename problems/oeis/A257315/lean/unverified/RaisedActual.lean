import RaisedFee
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

noncomputable def chargedPlaces (p j : ℕ) : Finset ℕ :=
  (Finset.range (j+2)).filter fun k => 0 < a k ∧ p ∣ a k ∧ a k < p^2

noncomputable def chargedLoss (l p j : ℕ) := ∑ k ∈ chargedPlaces p j, fallAmt l k

lemma mem_charged : k ∈ chargedPlaces p j ↔ k ≤ j+1 ∧ 0 < a k ∧ p ∣ a k ∧ a k < p^2 := by
  simp only [chargedPlaces,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

lemma below_charged {w : ℕ → ℝ} (hp : p.Prime) (hf : ∀ c ∈ S, 2 ≤ c ∧ c < p ∧ ∃ k ≤ j+1,
    a k = p*c ∧ w c ≤ fallAmt l k) : ∑ c ∈ S, w c ≤ chargedLoss l p j := by
  choose! f hh using fun c hc => (hf c hc).2.2
  have hin : Set.InjOn f S := by
    intro c hc d hd he
    exact Nat.eq_of_mul_eq_mul_left hp.pos
      ((hh _ hc).2.1.symm.trans ((congrArg a he).trans (hh _ hd).2.1))
  have hs : S.image f ⊆ chargedPlaces p j := by
    intro k hk
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨h2,hc',_⟩ := hf _ hc
    obtain ⟨ht,he,_⟩ := hh _ hc
    rw [mem_charged,he,sq]
    exact ⟨ht,Nat.mul_pos hp.pos (by omega),dvd_mul_right _ _,Nat.mul_lt_mul_of_pos_left hc' hp.pos⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (f := fallAmt l) (fun _ _ _ => le_max_right _ _))
  rw [Finset.sum_image hin]
  exact Finset.sum_le_sum (fun _ hc => (hh _ hc).2.2)

lemma LiftGain.full_charged (h : LiftGain l B p i) (hr : Regime l B) :
    fullSum l B p (a (i+1)) ≤ chargedLoss l p i := by
  apply below_charged h.fact.1
  intro c hc
  have hh := mem_bills.mp hc
  exact ⟨hh.1,hh.2.1,hh.paid hr h⟩

lemma sum_charged (hS : ∀ p ∈ S, f p < N ∧ LiftGain l B p (f p)) :
    ∑ p ∈ S, chargedLoss l p (f p) ≤ ∑ k ∈ Finset.range (N+1), fallAmt l k := by
  have hd : (S : Set ℕ).PairwiseDisjoint (fun p => chargedPlaces p (f p)) := by
    intro p hp q hq hn
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨_,hg,hp',h1⟩ := mem_charged.mp hk
    obtain ⟨_,_,hq',h2⟩ := mem_charged.mp hk'
    exact hn (unique_great_prime (hS _ hp).2.fact.1 (hS _ hq).2.fact.1 hp' hq' hg h1 h2)
  unfold chargedLoss
  rw [← Finset.sum_biUnion hd]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => le_max_right _ _)
  intro k hk
  obtain ⟨p,hp,hk⟩ := Finset.mem_biUnion.mp hk
  exact Finset.mem_range.mpr ((mem_charged.mp hk).1.trans_lt (Nat.succ_lt_succ (hS _ hp).1))
#print axioms sum_charged
