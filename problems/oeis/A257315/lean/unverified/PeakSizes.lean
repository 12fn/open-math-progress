import SparseHigh
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma Few.compose_power {f : ℕ → ℕ} (hf : Few f) (he : 1 ≤ e) :
    Few (fun X => f (X^e)) := by
  intro k hk
  obtain ⟨T,hT⟩ := hf (k*e) (Nat.mul_pos hk he)
  refine ⟨T,fun X hx => ?_⟩
  have h := hT (X^e) (hx.trans (Nat.le_self_pow (by omega) _))
  exact (Nat.pow_lt_pow_iff_left (by omega : e ≠ 0)).mp (by rwa [← pow_mul])

noncomputable def peakSize (X : ℕ) := sSup {k : ℕ | ∃ H ≤ lg X, capCount H = k}

lemma peakSize_spec (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X) :
    (∀ J ≤ lg X, capCount J ≤ peakSize X) ∧ ∃ H ≤ lg X, capCount H = peakSize X := by
  have hB := hr.2.1
  have ht := lg_le (by omega) hx
  let S := {k : ℕ | ∃ H ≤ lg X, capCount H = k}
  have hs : BddAbove S := by
    refine ⟨⌊Real.exp (lg X)⌋₊ ^ l,?_⟩
    rintro n ⟨J,hj,rfl⟩
    exact cap_uniform hnp hr ht hj
  exact ⟨fun J hj => le_csSup hs (show capCount J ∈ S from ⟨_,hj,rfl⟩),
    Nat.sSup_mem (show S.Nonempty from ⟨_,_,le_rfl,rfl⟩) hs⟩

def PowerPeaks (l : ℕ) : Prop :=
  ∃ k ≥ 1, ∀ n ≥ l, ∀ b A T : ℕ, ∃ X ≥ T, ∃ P : Finset ℕ,
    X ≤ P.card^k ∧ ∀ p ∈ P, A < p ∧ p ≤ X ∧ AtPeak l b n p

lemma power_peaks (hnp : ¬Perm) (hr : Regime l B) (h : ¬Few peakSize) :
    PowerPeaks l := by
  classical
  unfold Few at h
  push Not at h
  obtain ⟨k,hk,hk'⟩ := h
  refine ⟨2*k,by omega,fun n hn b A T => ?_⟩
  obtain ⟨D,hs,h3,hBD,h4⟩ := raise_seal hnp hr b
  let U := max (2*l*lg D) (lg (A+1))
  have hD : 2*l*lg D ≤ U := le_max_left _ _
  have ht := sealed_height hr hs hBD h4 hD
  let V : ℝ := l*(l*U)
  have hl : (2:ℝ) ≤ l := by exact_mod_cast hr.1
  have hb := lg_pos (by have := hr.2.1; omega : 1 < B)
  have hpos := ht.positive
  have hV : lg B ≤ V := by
    have hu : lg B ≤ U := by nlinarith [ht.floor]
    have h1 : U ≤ l*U := by nlinarith
    exact hu.trans (h1.trans (by unfold V; nlinarith))
  let M := max (⌊Real.exp V⌋₊ ^ l) 36
  obtain ⟨X,hX,hc⟩ := hk' (max B (max T (M^k+1)))
  have hmx := (Nat.pow_lt_pow_iff_left (by omega : k ≠ 0)).mp
    (by omega : M^k < (peakSize X)^k)
  obtain ⟨hbound,H,hH,he⟩ := peakSize_spec hnp hr (by omega : B ≤ X)
  have hgt : V < H := lt_of_not_ge fun hle =>
    hmx.not_ge (he ▸ (cap_uniform hnp hr hV hle).trans (le_max_left _ _))
  let J := H/l/l
  have hle : U < J := by
    unfold J
    rw [lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity),mul_comm U,mul_comm _ (l:ℝ)]
    exact hgt
  have heq : H = l*(l*J) := by unfold J; field_simp
  obtain ⟨P,hP,hp⟩ := peak_arithmetic hnp hr hn hs h3 hBD (hD.trans hle.le)
    (ht.up hle.le) heq (fun R hR => (hbound R (hR.trans hH)).trans_eq he.symm)
  have hm : 36 ≤ M := le_max_right _ _
  have h6 : 6 ≤ P.card := by omega
  refine ⟨X,by omega,P,hc.trans ?_,fun p h => ?_⟩
  · rw [pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_two]
    exact le_trans (by omega : peakSize X ≤ 6*P.card) (Nat.mul_le_mul_right _ h6)
  obtain ⟨hlo,hhi,ha⟩ := hp p h
  have hpp : 0 < p := Nat.pos_of_ne_zero (by
    intro hz; have hh := hpos.trans (hle.trans hlo); simp [hz,lg] at hh)
  have hat := lt_of_lg hpp ((show lg (A+1) ≤ U from le_max_right _ _).trans_lt
    (hle.trans hlo))
  exact ⟨by omega,le_of_lg (by have := hr.2.1; omega) (hhi.trans hH),ha⟩

#print axioms power_peaks

