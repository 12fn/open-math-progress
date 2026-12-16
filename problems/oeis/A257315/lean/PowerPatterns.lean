import ActiveDensity
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def PowerGroups (l m t : ℕ) : Prop :=
  ∃ W ≥ 2, ∀ k ≥ 1, ∀ b M : ℕ, ∃ A ≥ M, ∃ P T : Finset ℕ, A < P.card ∧ T.card^k < A ∧
    (∀ s ∈ T, A < s^(4*l) ∧ s ≤ A^(W*l) ∧ s.Prime ∧ GapThrough b s (t+1) m) ∧
    ∀ p ∈ P, A < p ∧ p ≤ A^W ∧ CommonPattern l m t b p T

lemma power_group (hnp : ¬Perm) (hr : Regime l B) (hm : l ≤ m)
    (hf : 2*m ≤ t+1) (ht : t ≤ l*m) (hpeak : Few peakSize)
    (h : ¬Few (activeCount m t)) (hs : Few (activeCount m (t+1))) :
    PowerGroups l m t := by
  classical
  have hl := hr.1
  obtain ⟨W,hw,hW⟩ := active_abundance h
  refine ⟨W,hw,fun k hk b M => ?_⟩
  obtain ⟨Z,hZ⟩ := waste_few hl hw hpeak t 1 le_rfl
  simp only [pow_one] at hZ
  obtain ⟨V,hV⟩ := hs.compose_power (by nlinarith : 1 ≤ W*l) k hk
  obtain ⟨D,hD⟩ := seal_exists hnp b
  let U := max M (max Z (max V (max (B^(4*l)) (max (a 3) (D^(4*l))))))
  obtain ⟨A,hA,hcnt⟩ := hW U
  unfold U at hA
  have hb := Nat.le_self_pow (by omega : 4*l ≠ 0) B
  obtain ⟨P,hP,hp⟩ := large_retained hnp hr hm hf ht hw (by omega) hcnt (hZ _ (by omega))
  let T := (activeSet m (t+1) (A^(W*l))).filter (fun s => A < s^(4*l))
  have hT : T.card ≤ activeCount m (t+1) (A^(W*l)) :=
    Finset.card_le_card (Finset.filter_subset _ _)
  refine ⟨A,by omega,P,T,hP,(Nat.pow_le_pow_left hT _).trans_lt (hV A (by omega)),?_,?_⟩
  · intro s hts
    obtain ⟨hs',hlo⟩ := Finset.mem_filter.mp hts
    obtain ⟨hhi,hact⟩ := mem_active.mp hs'
    have hlt : D < s := lt_of_not_ge fun hle => hlo.not_ge
      ((Nat.pow_le_pow_left hle _).trans (by omega))
    exact ⟨hlo,hhi,hact.1,hact.gap hD hlt (by omega)⟩
  intro p hp'
  obtain ⟨hlo,hhi,hret⟩ := hp p hp'
  have hd := Nat.le_self_pow (by omega : 4*l ≠ 0) D
  refine ⟨hlo,hhi,hret.pattern hr (by omega) hD (by omega) (by omega) T ?_⟩
  intro s hs'
  obtain ⟨h1,h2,h3⟩ := hs'
  have hle := h2.trans ((Nat.pow_le_pow_left hhi l).trans_eq (pow_mul A W l).symm)
  exact Finset.mem_filter.mpr ⟨mem_active.mpr ⟨hle,h3⟩,hlo.trans h1⟩

#print axioms power_group

lemma AllExcess.mono (h : AllExcess W) (hw : W ≤ U) : AllExcess U := by
  intro k hk b
  obtain ⟨T,hT⟩ := h k hk b
  refine ⟨max 1 T,fun X hx => ?_⟩
  obtain ⟨p,Y,hY,he⟩ := hT X (by omega)
  exact ⟨p,Y,hY.trans (Nat.pow_le_pow_right (by omega) hw),he⟩

def PowerProfile (l : ℕ) : Prop :=
  AllExcess (highWidth l) ∨ (PowerDeserts l ∧
    (PowerPeaks l ∨ ∀ m ≥ l, ∃ t, 2*m ≤ t+1 ∧ t ≤ l*m ∧ PowerGroups l m t))

lemma Regime.profile (hr : Regime l B) (hnp : ¬Perm) : PowerProfile l := by
  refine or_iff_not_imp_left.mpr (fun hno => ?_)
  have hd : ¬Few (desertCount l) := fun h =>
    hno ((excess_all hnp hr (sparse_powers hr h)).mono (by unfold highWidth; omega))
  unfold Few at hd
  push Not at hd
  refine ⟨hd,?_⟩
  by_cases hp : Few peakSize
  · refine Or.inr (fun m hm => ?_)
    have hns : ¬Few (activeCount m (2*m-1)) := fun ha =>
      hno (low_excess hnp hr hm ha hp)
    obtain ⟨t,hf,ht,h,hs⟩ := last_power_activity hr hns
    exact ⟨t,hf,ht,power_group hnp hr hm hf ht hp h hs⟩
  exact Or.inl (power_peaks hnp hr hp)

theorem power_profiles (hnp : ¬Perm) :
    ∃ l ≥ 2, AllExcess (highWidth l) ∨ (PowerDeserts l ∧
      (PowerPeaks l ∨ ∀ m ≥ l, ∃ t, 2*m ≤ t+1 ∧ t ≤ l*m ∧ PowerGroups l m t)) := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  exact ⟨l,hr.1,hr.profile hnp⟩

#print axioms power_profiles
