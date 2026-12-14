import LossAccount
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

def fixedHits (l p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun c => 2 ≤ c ∧ c^l ≤ p ∧ (p*c-32).Prime

lemma mem_fixedHits (hl : 2 ≤ l) :
    c ∈ fixedHits l p ↔ 2 ≤ c ∧ c^l ≤ p ∧ (p*c-32).Prime := by
  simp only [fixedHits,Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
  rintro ⟨hc,hh,_⟩
  exact (by simpa using Nat.pow_lt_pow_right (by omega : 1 < c) (by omega : 1 < l) :
    c < c^l).trans_le hh

lemma fixedHits_active (hl : 2 ≤ l) (hp : p.Prime) :
    fixedHits l p ⊆ activeHits l p := by
  intro c hc
  have hlt := (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
  obtain ⟨hc',hcl,hpr⟩ := (mem_fixedHits hl).mp hc
  have hh := hcl.trans_lt (lt_mul_of_one_lt_right hp.pos (by omega : 1 < c))
  exact mem_activeHits.mpr ⟨⟨hc',hlt,hpr,Or.inl hh⟩,hh⟩

lemma fixed_weight (hl : 2 ≤ l) (hp : p.Prime) (hb : B^(l+1) ≤ p)
    (hc : c ∈ fixedHits l p) : logStep l ≤ hitWeight l B p c := by
  obtain ⟨hc,hcp,_⟩ := (mem_fixedHits hl).mp hc
  have hm := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p (by omega : 0 < c))
  have hd : 1 < hitCeiling l B c := (one_lt_pow₀ (by omega : 1 < c)
    (by decide : 2 ≠ 0)).trans_le (le_max_left _ _)
  apply le_max_of_le_left
  apply height_gap hm hd (by omega : 1 ≤ l)
  have hle : hitCeiling l B c ≤ (max B c)^l := max_le
    ((Nat.pow_le_pow_right (by omega : 0 < c) hl).trans (Nat.pow_le_pow_left (le_max_right _ _) _))
    (Nat.pow_le_pow_left (max_le_max_left B (Nat.minFac_le (by omega : 0 < c))) l)
  apply (Nat.pow_le_pow_left hle (l+1)).trans
  rw [← pow_mul,mul_comm l,pow_mul]
  apply Nat.pow_le_pow_left
  rcases le_total B c with h|h
  · rw [max_eq_right h,pow_succ]; exact Nat.mul_le_mul_right c hcp
  rw [max_eq_left h]
  exact hb.trans (Nat.le_mul_of_pos_right _ (by omega))

lemma fixed_count (hl : 2 ≤ l) (hp : p.Prime) (hb : B^(l+1) ≤ p) :
    (fixedHits l p).card * logStep l ≤ ∑ c ∈ activeHits l p, hitWeight l B p c := by
  have hle := Finset.sum_le_sum (s := fixedHits l p) (fun _ hc => fixed_weight hl hp hb hc)
  rw [Finset.sum_const,nsmul_eq_mul] at hle
  exact hle.trans (Finset.sum_le_sum_of_subset_of_nonneg (fixedHits_active hl hp)
    (fun _ _ _ => le_max_right _ _))

structure ScarceTerminal (l B K p : ℕ) : Prop where
  prime : p.Prime
  desert : Desert (branchPower l K) p
  weight : ∑ c ∈ activeHits l p, hitWeight l B p c < 2*K*lg l
  few : (fixedHits l p).card * logStep l < 2*K*lg l

lemma branch_lt (hl : 2 ≤ l) (K : ℕ) : l < branchPower l K :=
  (show l < l*2 by omega).trans_le
    (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < l) (2*K)))

lemma scarce_gain (hr : Regime l B) (hi : 3 ≤ i)
    (hg : B^(branchPower l K) < joint i) (hgain : 0 < gain i)
    (hn : i+1 < N) (hu : ¬Funded l K N (joint i)) : ScarceTerminal l B K (joint i) := by
  have hp := (joint_spec (by omega : 2 ≤ i)).2.1
  have hb := hr.2.1
  have hb' := (Nat.pow_le_pow_right (by omega : 0 < B) (branch_le hr.1 K)).trans_lt hg
  have hl := (gain_account hr hi hb' hgain (by omega : i < N)).trans_lt
    (lt_of_not_ge (show ¬2*K*lg l ≤ account N (joint i) from fun he => hu ⟨hp,he⟩))
  exact ⟨hp,by
    by_contra hnd
    exact hu (root_by_gain hr hi hn hg hgain hnd).funded,
    hl,(fixed_count hr.1 hp ((Nat.pow_le_pow_right (by omega) (branch_lt hr.1 K)).trans hg.le)).trans_lt hl⟩
#print axioms scarce_gain
