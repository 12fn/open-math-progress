import PeakPatterns
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma raise_seal (hnp : ¬Perm) (_hr : Regime l B) (b : ℕ) :
    ∃ D, Sealed b D ∧ a 3 ≤ D ∧ B^(2*l) ≤ D ∧ capped 4 ≤ D := by
  obtain ⟨D,hs⟩ := seal_exists hnp b
  refine ⟨max D (max (a 3) (max (B^(2*l)) (capped 4))),
    ⟨hs.1.trans (le_max_left _ _),fun i hi h => hs.2 i hi (lt_of_le_of_lt (le_max_left _ _) h)⟩,
    by omega,by omega,by omega⟩

lemma sealed_height (hr : Regime l B) (hs : Sealed b D) (hB : B^(2*l) ≤ D)
    (h4 : capped 4 ≤ D) (hD : 2*l*lg D ≤ J) : HighEnough l B J := by
  have hl := hr.1
  have hb := hr.2.1
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hge := hs.1
  have hp := lg_pos (by omega : 1 < D)
  have hle : lg D ≤ J := by nlinarith
  have hh := lg_le (by omega : 0 < B)
    ((Nat.le_self_pow (by omega : 2*l ≠ 0) B).trans hB)
  exact ⟨hp.trans_le hle,(lg_le (capped_pos (by decide)) h4).trans hle,
    le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) hD⟩

def IncreasingPeaks : Prop := ∀ M : ℕ, ∃ H, M < capCount H

lemma IncreasingPeaks.choose (h : IncreasingPeaks) (hnp : ¬Perm) (hr : Regime l B)
    (hu : lg B ≤ U₀) (M : ℕ) :
    ∃ H > U₀, M < capCount H ∧ ∀ R ≤ H, capCount R ≤ capCount H := by
  obtain ⟨J,hJ⟩ := h (max M (⌊Real.exp U₀⌋₊^l))
  have ht : U₀ < J := lt_of_not_ge (fun hle =>
    hJ.not_ge ((cap_uniform hnp hr hu hle).trans (le_max_right _ _)))
  obtain ⟨H,hH,hmax⟩ := cap_peak hnp hr (hu.trans ht.le)
  have hh := hJ.trans_le (hmax J le_rfl)
  exact ⟨H,lt_of_not_ge (fun hle =>
    hh.not_ge ((cap_uniform hnp hr hu hle).trans (le_max_right _ _))),
    lt_of_le_of_lt (le_max_left _ _) hh,fun R hR => hmax R (hR.trans hH)⟩

lemma choose_above (h : IncreasingPeaks) (hnp : ¬Perm) (hr : Regime l B)
    (ht : HighEnough l B U₀) (M : ℕ) :
    ∃ J > U₀, M < capCount (l*(l*J)) ∧ ∀ R ≤ l*(l*J), capCount R ≤ capCount (l*(l*J)) := by
  have hl := hr.1
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hpos := ht.positive
  have hb := lg_pos (by have := hr.2.1; omega : 1 < B)
  have hh : lg B ≤ l*(l*U₀) := by
    have hu : lg B ≤ U₀ := by nlinarith [ht.floor]
    have h1 : U₀ ≤ l*U₀ := by nlinarith
    exact hu.trans (h1.trans (by nlinarith))
  obtain ⟨H,hH,hc,hmax⟩ := h.choose hnp hr hh M
  let J := H/l/l
  have hle : U₀ < J := by
    unfold J
    rwa [lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity),
      mul_comm U₀,mul_comm _ (l:ℝ)]
  have he : l*(l*J) = H := by unfold J; field_simp
  exact ⟨J,hle,by rwa [he],by rwa [he]⟩

#print axioms choose_above


def PackedPeaks (l : ℕ) : Prop :=
  ∀ n ≥ l, ∀ b M A : ℕ, ∃ X > A, ∃ S : Finset ℕ, M < S.card ∧
    ∀ p ∈ S, X ≤ p ∧ p ≤ X^(l^2) ∧ AtPeak l b n p

lemma IncreasingPeaks.packed (h : IncreasingPeaks) (hnp : ¬Perm) (hr : Regime l B) :
    PackedPeaks l := by
  intro n hn b M A
  obtain ⟨D,hs,h3,hBD,h4⟩ := raise_seal hnp hr b
  let U := max (2*l*lg D) (lg (A+1))
  have hD : 2*l*lg D ≤ U := le_max_left _ _
  have ht := sealed_height hr hs hBD h4 hD
  obtain ⟨J,hJ,hc,hmax⟩ := choose_above h hnp hr ht (6*M)
  obtain ⟨S,hS,hp⟩ := peak_arithmetic hnp hr hn hs h3 hBD (hD.trans hJ.le)
    (ht.up hJ.le) rfl hmax
  have hs' : S.Nonempty := Finset.card_pos.mp (by omega)
  let X := S.min' hs'
  have hx : X ∈ S := S.min'_mem hs'
  have hpos (p : ℕ) (hp' : p ∈ S) : 0 < p := by
    have hpos := ht.positive.trans (hJ.trans (hp _ hp').1)
    exact Nat.pos_of_ne_zero (by intro he; simp [he,lg] at hpos)
  have hX := (hp X hx).1
  have hAX := lt_of_lg (hpos X hx)
    ((show lg (A+1) ≤ U from le_max_right _ _).trans_lt (hJ.trans hX))
  refine ⟨X,by omega,S,by omega,fun p hp' => ⟨S.min'_le _ hp',?_,(hp _ hp').2.2⟩⟩
  apply le_of_lg (pow_pos (hpos X hx) _)
  rw [lg_pow,Nat.cast_pow,pow_two,mul_assoc]
  exact (hp _ hp').2.1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hX.le (by positivity)) (by positivity))

#print axioms IncreasingPeaks.packed
