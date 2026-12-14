import Obstruction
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

def sampledBound (l n : ℕ) := 2^((l-1)^n)
def BoundedDeficit (l : ℕ) : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, n ≤ k + (bareSet l (sampledBound l n)).card

lemma sample_height (hl : 3 ≤ l) (n : ℕ) :
    height (sampledBound l n) = height 2 + n * lg (l-1) := by
  have h1 : 0 < l-1 := by omega
  unfold sampledBound lg
  rw [height_power (by decide : 1 < 2) (pow_pos h1 n),Nat.cast_pow,Real.log_pow]

lemma BareCount.natural (h : BareCount l) (hl : 3 ≤ l) : BoundedDeficit l := by
  obtain ⟨C,hc⟩ := h
  have hg := lg_pos (by omega : 1 < l-1)
  obtain ⟨k,hk⟩ := exists_nat_gt ((C - height 2) / lg (l-1))
  have hgt := (div_lt_iff₀ hg).mp hk
  refine ⟨k,fun n => ?_⟩
  have hh := hc (sampledBound l n) (Nat.le_self_pow
    (pow_ne_zero n (by omega : l-1 ≠ 0)) _)
  rw [sample_height hl] at hh
  have he : (n:ℝ) ≤ k + ((bareSet l (sampledBound l n)).card : ℝ) := by
    apply le_of_mul_le_mul_right _ hg
    linarith
  exact_mod_cast he

lemma bareSet_mono (l : ℕ) (h : X ≤ Y) : bareSet l X ⊆ bareSet l Y := by
  classical
  exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ h))

lemma BoundedDeficit.real (h : BoundedDeficit l) (hl : 3 ≤ l) : BareCount l := by
  obtain ⟨k,hk⟩ := h
  have hg := lg_pos (by omega : 1 < l-1)
  refine ⟨height 2 + (k+1:ℝ)*lg (l-1),fun X hx => ?_⟩
  let n := Nat.log (l-1) (Nat.log 2 X)
  have h1 : 0 < Nat.log 2 X := Nat.log_pos (by decide) hx
  have hlo : sampledBound l n ≤ X :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_log_le_self _ h1.ne')).trans
      (Nat.pow_log_le_self _ (by omega))
  have hhi : X < sampledBound l (n+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.lt_pow_succ_log_self (by omega : 1 < l-1) _))
  have hh := height_mono hx hhi.le
  rw [sample_height hl,Nat.cast_add,Nat.cast_one] at hh
  have hcnt : n ≤ k + (bareSet l X).card :=
    (hk n).trans (Nat.add_le_add_left (Finset.card_le_card (bareSet_mono l hlo)) _)
  have hreal : (n:ℝ) ≤ k + ((bareSet l X).card:ℝ) := by exact_mod_cast hcnt
  linarith [mul_le_mul_of_nonneg_right hreal hg.le]

theorem natural_obstruction (hnp : ¬Perm) :
    ∃ L ≥ 3, ∀ l ≥ L, BoundedDeficit l := by
  obtain ⟨_,_,L,hl,h⟩ := (simultaneous_obstructions hnp).1
  exact ⟨L,hl,fun l hv => (h l hv).bare.natural (hl.trans hv)⟩

theorem perm_of_natural_deficits
    (hh : ∀ L ≥ 3, ∃ l ≥ L, ∀ k : ℕ, ∃ n : ℕ,
      k + (bareSet l (2^((l-1)^n))).card < n) : Perm := by
  by_contra hn
  obtain ⟨L,hl,h⟩ := natural_obstruction hn
  obtain ⟨l,hv,hf⟩ := hh L hl
  obtain ⟨k,hk⟩ := h l hv
  obtain ⟨n,hn⟩ := hf k
  exact hn.not_ge (hk n)
#print axioms perm_of_natural_deficits
#print axioms BoundedDeficit.real

def finiteCandidates (l X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter fun p => p.Prime ∧
    (∀ c ∈ Finset.Ico 2 p, (p*c-32).Prime → (p*c)^2 ≤ c^(l^2)) ∧
    ((∀ c ∈ Finset.Ico 2 p, (p*c-32).Prime → p*c < c.minFac^(l^2)) ∨
      (((p-32).Prime ∧ ∀ c ∈ Finset.Ico 2 p, (p*c-32).Prime → p*c ≤ c^l) ∧
        ∃ e ∈ Finset.Ico 2 p, (p*e-32).Prime ∧ p < e.minFac^l ∧
          ∀ c ∈ Finset.Icc 2 e, (p*c-32).Prime → p*c < c.minFac^(2*l)))

lemma large_multiplier (hl : 2 ≤ l) (hc : 2 ≤ c) (hp : p ≤ c) :
    p*c ≤ c^l ∧ (p*c)^2 ≤ c^(l^2) := by
  have h : p*c ≤ c^l := (Nat.mul_le_mul_right c hp).trans
    (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) hl)
  exact ⟨h,from_large_hit hl hc h⟩

lemma finiteCandidates_eq (hl : 2 ≤ l) (X : ℕ) :
    finiteCandidates l X = bareSet l X := by
  classical
  ext p
  rw [finiteCandidates,bareSet,Finset.mem_filter,Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hp,h1,h2⟩
    refine ⟨hp,fun c hc hpr => ?_,?_⟩
    · rcases lt_or_ge c p with ht|ht
      · exact h1 c (Finset.mem_Ico.mpr ⟨hc,ht⟩) hpr
      exact (large_multiplier hl hc ht).2
    rcases h2 with h|⟨⟨h,h3⟩,e,he,h4,h5,h6⟩
    · exact .inl fun c hc hcp => h c (Finset.mem_Ico.mpr ⟨hc,hcp⟩)
    obtain ⟨he2,hep⟩ := Finset.mem_Ico.mp he
    refine .inr ⟨⟨h,fun c hc hpr => ?_⟩,e,he2,hep,h4,h5,
      fun c hc hce => h6 c (Finset.mem_Icc.mpr ⟨hc,hce⟩)⟩
    rcases lt_or_ge c p with ht|ht
    · exact h3 c (Finset.mem_Ico.mpr ⟨hc,ht⟩) hpr
    exact (large_multiplier hl hc ht).1
  rintro ⟨hp,h1,h2⟩
  refine ⟨hp,fun c hc => h1 c (Finset.mem_Ico.mp hc).1,?_⟩
  rcases h2 with h|⟨⟨h,h3⟩,e,he2,hep,h4,h5,h6⟩
  · exact .inl fun c hc => h c (Finset.mem_Ico.mp hc).1 (Finset.mem_Ico.mp hc).2
  exact .inr ⟨⟨h,fun c hc => h3 c (Finset.mem_Ico.mp hc).1⟩,e,
    Finset.mem_Ico.mpr ⟨he2,hep⟩,h4,h5,fun c hc =>
      h6 c (Finset.mem_Icc.mp hc).1 (Finset.mem_Icc.mp hc).2⟩

theorem perm_of_finite_deficits
    (hh : ∀ L ≥ 3, ∃ l ≥ L, ∀ k : ℕ, ∃ n : ℕ,
      k + (finiteCandidates l (2^((l-1)^n))).card < n) : Perm := by
  apply perm_of_natural_deficits
  intro L hL
  obtain ⟨l,hl,h⟩ := hh L hL
  refine ⟨l,hl,fun k => ?_⟩
  obtain ⟨n,hn⟩ := h k
  rw [finiteCandidates_eq (by omega : 2 ≤ l)] at hn
  exact ⟨n,hn⟩
#print axioms perm_of_finite_deficits
