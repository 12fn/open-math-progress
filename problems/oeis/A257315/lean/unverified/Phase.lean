import FixedTrace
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

noncomputable def variationTo (i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (i+1), gain j) + ∑ j ∈ Finset.range (i+1), loss j

noncomputable def phaseWidth (l K : ℕ) : ℝ := 4*K*lg l

noncomputable def phaseNo (l K i : ℕ) := ⌊variationTo i / phaseWidth l K⌋₊

lemma width_pos (hl : 2 ≤ l) (hk : 1 ≤ K) : 0 < phaseWidth l K := by
  have hh := lg_pos (by omega : 1 < l)
  unfold phaseWidth
  positivity

lemma variation_nonneg (i : ℕ) : 0 ≤ variationTo i :=
  add_nonneg (Finset.sum_nonneg fun j _ => gain_nonneg j)
    (Finset.sum_nonneg fun j _ => loss_nonneg j)

lemma variation_mono : Monotone variationTo := by
  intro i j hij
  have hs := Finset.range_mono (Nat.succ_le_succ hij)
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => gain_nonneg k))
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => loss_nonneg k))

lemma phase_mono (hl : 2 ≤ l) (hk : 1 ≤ K) : Monotone (phaseNo l K) := by
  intro i j hij
  exact Nat.floor_mono (div_le_div_of_nonneg_right (variation_mono hij) (width_pos hl hk).le)

lemma phase_bounds (hl : 2 ≤ l) (hk : 1 ≤ K) (i : ℕ) :
    phaseNo l K i * phaseWidth l K ≤ variationTo i ∧
      variationTo i < (phaseNo l K i + 1 : ℝ) * phaseWidth l K := by
  have hp := width_pos hl hk
  exact ⟨(le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (variation_nonneg _) hp.le)),
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)⟩

lemma phase_height (hl : 2 ≤ l) (hk : 1 ≤ K) (he : phaseNo l K i = phaseNo l K j) :
    height (adjusted (i+1)) ≤ height (adjusted (j+1)) + phaseWidth l K := by
  have hi := phase_bounds hl hk i
  have hj := phase_bounds hl hk j
  rw [he] at hi
  have h1 := height_telescope (i+1)
  have h2 := height_telescope (j+1)
  unfold variationTo at hi hj
  rcases le_total i j with hij|hij
  · have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hij)) (fun k _ _ => gain_nonneg k)
    linarith
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hij)) (fun k _ _ => loss_nonneg k)
  linarith

lemma joint_adjusted (hr : Regime l B) (hi : 2 ≤ i) (hg : B ≤ joint i) :
    joint i ≤ adjusted (i+1) ∧ adjusted (i+1) ≤ joint i^l := by
  have hp := joint_spec hi
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hle := Nat.le_of_dvd (by omega : 0 < a (i+1)) hp.2.2.2
  have hb := adjusted_bounds (by omega : 3 ≤ i+1)
  refine ⟨hle.trans hb.1,?_⟩
  by_cases hpr : (a (i+1)).Prime
  · have he := (Nat.prime_dvd_prime_iff_eq hp.2.1 hpr).mp hp.2.2.2
    apply hb.2.trans
    rw [← he]
    exact Nat.pow_le_pow_right hp.2.1.pos hr.1
  rw [adjusted_eq hpr]
  exact (hr.2.2.1 _ hg).2 i hi _ hp.2.1 hp.2.2.1 le_rfl
#print axioms phase_height

def phaseExp (l K : ℕ) := l^(4*K+1)

def NearRoot (l K p q : ℕ) := p ≤ q^(phaseExp l K) ∧ q ≤ p^(phaseExp l K)

lemma phase_le (hr : Regime l B) (hk : 1 ≤ K)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hb : B ≤ joint i) (hb' : B ≤ joint j)
    (he : phaseNo l K i = phaseNo l K j) : joint i ≤ joint j ^ phaseExp l K := by
  have hl := hr.1
  have hpi := (joint_spec hi).2.1.one_lt
  have hpj := (joint_spec hj).2.1.one_lt
  have h1 := height_mono hpi (joint_adjusted hr hi hb).1
  have h2 := height_mono (adjusted_ge (by omega : 3 ≤ j+1)) (joint_adjusted hr hj hb').2
  rw [height_power hpj (by omega : 1 ≤ l)] at h2
  have h3 := phase_height hr.1 hk he
  have hp : 0 < phaseExp l K := pow_pos (by omega : 0 < l) _
  by_contra! hlt
  have hh := height_strict (one_lt_pow₀ hpj hp.ne') hlt
  rw [height_power hpj hp,phaseExp,Nat.cast_pow,Real.log_pow] at hh
  push_cast at hh
  unfold phaseWidth lg at h3
  linarith

lemma phase_near (hr : Regime l B) (hk : 1 ≤ K)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hb : B ≤ joint i) (hb' : B ≤ joint j)
    (he : phaseNo l K i = phaseNo l K j) : NearRoot l K (joint i) (joint j) :=
  ⟨phase_le hr hk hi hj hb hb' he,phase_le hr hk hj hi hb' hb he.symm⟩

def IsMarker (l K i : ℕ) := phaseNo l K (i-1) < phaseNo l K i

noncomputable def markerTimes (l K N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter fun i => phaseNo l K (i-1) < phaseNo l K i

noncomputable def markers (l K N : ℕ) := (markerTimes l K N).image joint

lemma marker_mem (hi : i ≤ N) (hm : IsMarker l K i) : joint i ∈ markers l K N :=
  Finset.mem_image_of_mem _ (show i ∈ markerTimes l K N from
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),hm⟩)

lemma markers_size (hl : 2 ≤ l) (hk : 1 ≤ K) (N : ℕ) :
    (markers l K N).card ≤ phaseNo l K N := by
  have hm := phase_mono hl hk
  refine (Finset.card_image_le (s := markerTimes l K N) (f := joint)).trans ?_
  have hs : (markerTimes l K N).card ≤ (Finset.Ioc 0 (phaseNo l K N)).card := by
    apply Finset.card_le_card_of_injOn (phaseNo l K)
    · intro i hi
      obtain ⟨hi,hlt⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hlt,
        hm (Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    rcases lt_trichotomy i j with h|h|h
    · exact (hj'.not_ge (he.ge.trans (hm (by omega : i ≤ j-1)))).elim
    · exact h
    exact (hi'.not_ge (he.le.trans (hm (by omega : j ≤ i-1)))).elim
  simpa using hs
#print axioms markers_size
#print axioms phase_near
